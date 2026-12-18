-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece291_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:21.054482+00:00
-- url     : https://prove2.me/submissions/54c5079a-d4c3-4887-b153-8b2673511210

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Theorems.hex_f1.hex_aa.Thm_OAI_NumberTheory_Beal_Mordell_Check_fast_eq_q852
import Theorems.hex_5d.hex_75.Thm_OAI_NumberTheory_Beal_Mordell_Check_sound_q852

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificate

Kernel-checked proof of the finite exclusion. Each large integer literal
below is a tape of witness data for a piece of the search. We rely on Lean
kernel reduction on naturals. Each piece certifies that the optimized
checker returned exactly 1 (success) on its interval and tape: this proof
of equality is just reflexivity.

The Python in the comment is for reproducibility of the data; **not**
used by Lean and **not** needed to trust the proof.

### How the data was found (explanation only)

The checker proofs don't depend on any of this. To find a witness for a
form, exponent, and line information (if applicable), the idea is:

* Look for a projective root of the cubic mod T (respecting the line
  mod 3 when supplied). Use Newton lifting. For a simple starting value,
  use coordinates adapted to the Hessian, which should have rank one
  mod |z|: take a basis v,w with H(v) a unit and w in the kernel.
  One can then expect F(v+xw) to look quite linear mod |z|. If 3 divides
  z, divide out a 3 and use the line for any ambiguity.
* Take the lattice of vectors aligned with the root mod T (mod T/3 if
  divisible by 3). We choose a short vector in the lattice in a suitable
  metric via binary lattice reduction, and take the primitive part.
  This is to trade off good archimedean behavior against large gcd of
  F with T (still giving a good lower bound on the determinant).
* For a radial witness, use the same positive metric as in Reduction.
  For angular witnesses targeting L < H(t) ≤ U, seek vectors near each
  real projective root r. Heuristic: write x = h(r,p), y = det(p,r).
  By the bracket and syzygy,

      H(p) = (x² − z y²) / H(r),
      F(p)² = y² (3 x² + z y²)² / H(r)³.

  Near r, dividing the left side of the angular test inequality by
  2 H(p)² gives approximately

      (T² x² + 9 U L² y²) / H(r).

  Thus a natural metric for the shortest-vector call. Limit the band
  width by trial and error, to have the checks pass.
-/

/-
Python 3.10+. Prints the section between BEGIN/END markers below.

from math import gcd, isqrt

TOP = 93750000000
DIRS = ((1,0), (0,1), (1,1), (1,-1))
BIAS = 2**19

def add(p, n, q):
    return p[0] + n*q[0], p[1] + n*q[1]

def det(p, q):
    return p[0]*q[1] - p[1]*q[0]

def dehom(p):
    x, y = p
    n = gcd(x, y) * (-1 if x < 0 else 1)
    return x//n, y//n

def gauss(p, q, dot):
    # Shorten q by p; repeat until reduced.
    a, b, c = dot(p,p), dot(p,q), dot(q,q)
    for _ in range(1000):
        if a > c:
            a, c, p, q = c, a, q, p
        if 2*abs(b) <= a:
            return p, q
        k = (2*b + a) // (2*a)
        q = add(q, -k, p)
        c += k*(k*a - 2*b)
        b -= k*a
    raise ValueError("reduction")

def lattice(Z, F, dot, T, line):
    # Find F(v + Xw) = 0 mod T. Adapt the basis to make this easy.
    v = next((1,y) for y in range(Z) if gcd(Z, dot((1,y), (1,y))) == 1)
    k = dot(v,(0,1))*pow(dot(v,v), -1, Z) % Z
    w = add((0,1), -k, v)
    g = gcd(Z,3)
    # Interpolate F(v + Xw)/g. Then linear start and Newton lift.
    a, d = F(v)//g, F(w)//g
    plus, minus = F(add(v,1,w))//g, F(add(v,-1,w))//g
    b, c = (plus-minus)//2 - d, (plus+minus)//2 - a
    s = Z//g
    x = -a*pow(b, -1, s) % s
    if line and s % 3:
        x = next(t for t in range(x,3*s,s) if det(add(v,t,w), line) % 3 == 0)
        s *= 3
    while s < T//g:
        # All prime factors now present.
        s = gcd(s*s, T//g)
        deriv = b + x*(2*c + x*3*d)
        x = (x - (a+x*(b+x*(c+x*d)))*pow(deriv, -1, s)) % s
    return add(v,x,w), add((0,0),s,w)

def roots(a,b,c,d,z):
    # Integer approximations to real roots used to aim witnesses.
    D = 2**180
    if a == 0:
        yield (1,0)
        if z < 0:
            v = isqrt((9*c*c - 12*b*d)*D*D)
            yield (-3*c*D-v, 6*b*D)
            yield (-3*c*D+v, 6*b*D)
        return
    extrema = []
    if z < 0:
        v = isqrt((b*b - a*c)*D*D)
        extrema = [(-b*D-v)//a, (-b*D+v)//a]
    stop = (2 + 3*b + 3*abs(c) + abs(d))*D
    b,c,d = 3*b*D, 3*c*D**2, d*D**3
    up = True
    for lo,hi in zip([-stop]+extrema, extrema+[stop]):
        while hi-lo > 1:
            x = (lo+hi)//2
            if (d+x*(c+x*(b+x*a)) >= 0) == up:
                hi = x
            else:
                lo = x
        yield (hi,D)
        up = not up

def solve(tape, z, roots, F, dot, m, T, line):
    Z, weight = abs(z), z + abs(z)

    def metric(r,s,t):
        return lambda p,q: s*dot(p,r)*dot(q,r) + t*det(p,r)*det(q,r)

    radial_metric = dot if z < 0 else metric(roots[0], 1, z)
    p,q = gauss(*lattice(Z, F, dot, T, line), radial_metric)

    def stats(v):
        f,h = F(v), dot(v,v)
        k = 1 if line and det(v,line) % 3 == 0 else 3
        n = gcd(T,f)
        return f,h, n//gcd(n, 3*(k*h)**m), h**3 + weight*f*f

    def emit(b, vectors):
        tape.append((7,b))
        for x,y in vectors:
            n = max(x.bit_length()-1, y.bit_length())
            tape.extend([(6,n), (n+1,x), (n+1,y + 2**n)])

    def band(L,U):
        vs = []
        for r in roots:
            t,_ = gauss(p,q, metric(r, T*T, 9*U*L*L))
            v = dehom(t)
            f,h,M,S = stats(v)
            if 2*(L*L*U*f*f + T*T*S) >= (M*L*h)**2:
                return
            vs.append(v)
        if z < 0:
            r,s,t = vs
            if dot(r,s)*dot(s,t)*dot(t,r) > 0:
                return
        return vs

    v = dehom(p)
    f,h,M,S = stats(v)
    b = next(i for i in range(64,-1,-1)
             if S*(2**(3*i) + weight*T*T) < (Z*M*M)**3)
    emit(b, [v])
    while b < 64:
        for i in range(64,b,-1):
            vs = band(2**b, 2**i)
            if vs:
                emit(i, vs)
                b = i
                break
        else:
            raise ValueError("band")

def leaf(a,b,c,d,tape):
    # Mirrors 'form', 'sieve'. If no tape, just for chunk cost.
    if (b*c-a*d) % 2:
        return 2
    A,B,C = b*b-a*c, (b*c-a*d)//2, c*c-b*d
    z = B*B-A*C
    Z = abs(z)
    cost = 4
    if Z<2 or 3*A*A > 4*Z or 27*a**4 > 256*Z or gcd(A,B,C) != 1:
        return cost

    def F(p):
        x,y = p
        return a*x**3 + 3*x*y*(b*x+c*y) + d*y**3

    def dot(p,q):
        (x,y),(u,v) = p,q
        return A*x*u + B*(x*v+y*u) + C*y*v

    aims = None
    for m in range(5,84):
        T = Z**m
        if T*T*Z > 2**167:
            break
        cost += 5
        if Z % 3:
            lines = [None] if any(F(v)%9 in (T%9, -T%9) for v in DIRS) else []
        else:
            lines = [v for v in DIRS if F(v)%9 == 0 and dot(v,v)%3]
        for r in lines:
            cost += 9 if T.bit_length() > 60 else 25
            if tape is not None:
                if aims is None:
                    aims = list(roots(a,b,c,d,z))
                solve(tape, z, aims, F, dot, m, T, r)
    return cost

def digit_info(pref):
    if not pref:
        return 3750000000, 25, lambda a: a
    if len(pref)==1:
        a, = pref
        return 150000000, (a or 14), lambda b: b-(a==0)
    if len(pref)==2:
        a,b = pref
        return 300000, (445 if a else 2*b), lambda c: 222-(b*b-a*c) if a else c
    a,b,c = pref
    bound = 37169 if a else min(37169, 204*b*b)
    A = b*b-a*c

    def digit(d):
        t = b*c-a*d
        if 2*b*A-a*t < 0:
            return -1
        return max(-1, 4*bound + t*t - 4*A*(c*c-b*d))

    return 1, 8*bound+1, digit

def scan(left, right, tape, pref=(), key=0):
    # Mirrors 'search'. Emit tape and yield cost events.
    if len(pref)==4:
        yield key, leaf(*pref,tape)
        return
    w,n,digit = digit_info(pref)

    def lower(k):
        x,y = -BIAS, BIAS-1
        while y-x > 1:
            m = (x+y)//2
            if digit(m) < k:
                x = m
            else:
                y = m
        return y

    yield key, 8
    i = lower(min(n, max(0,(left-key)//w)))-1
    j = lower(min(n, (right-key+w-1)//w))
    if tape is not None:
        tape.extend([(20,i+BIAS), (20,j+BIAS)])
    for x in range(i+1,j):
        yield from scan(left, right, tape, pref+(x,), key+w*digit(x))

def chunks():
    left = cost = 0
    for key,c in scan(0, TOP, None):
        if cost+c > 3000 and key > left:
            yield left,key
            left,cost = key,0
        cost += c
    yield left,TOP

def join(i,j,depth=0):
    if i+1 == j:
        return f"piece{i}"
    m = (i+j)//2
    sep = ("\n" + "  "*(depth+2)) if j-i > 4 else " "
    return "(Chunk.join" + sep + join(i,m,depth+1) + sep + join(m,j,depth+1) + ")"

def generate():
    for i,(left,right) in enumerate(chunks()):
        tape = []
        for _ in scan(left, right, tape):
            pass
        n = 1
        for b,x in reversed(tape):
            n = n*2**b + x
        print(f"private theorem piece{i} : Chunk {left} {right} :=\n"
              f"  certify {hex(n)} (by inline_nat_rfl)\n")
    print("public theorem exclusion : Exclusion :=")
    print("  Chunk.all\n  " + join(0,i+1))

generate()

-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

private theorem certify {l r : ℕ} (tape : ℕ) (h : Check.fast l r tape = 1) :
    Chunk l r := by
  rw [Check.fast_eq_q852] at h
  exact Check.sound_q852 ⟨tape, h.symm ▸ Nat.one_ne_zero⟩

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem piece291_q852_oai : Chunk 7715262712 7716448684 :=
  certify 0x300002fffff0017effffb6aaa4b96d505595d9672c0cfb48462c6dc5e344e8960220ca6bcdef1bad44b3240cdef28ed4d882615e6196033785305cf711d324d2cb01b2b29c3a58e0d70ae52580ee9ee62feee7baa92dccd0200726b73ad7641652709a03dd9b991b7a4951a02c702fc172aa219ceb1144ee5819310f04087d109323dc903524bc76db6a3d7c0c492044670383fbd74b9046f4b01b0284d20bcf3b91f026580921f9755beebf1c9ba490292b64258764087e11492052f727a7d73377960572402452b1bff86088169e648185944e2db86ad5459b49017ec11c361fe9c5bf7f9204cce49490ec42eedf2f2408767d4eb7ef93fef76a4807497da4fc3abc2d73b1c0e2ea52bc2e757e647628021697e6ea01d5a0e931c02d45bb5722025ecbb38e042dc5540c6eb39c92212401194fc63ae367f51022817b7c0bc5b2e1e46fc51c07d4a817b2dc395c614a4810f3e05aa769efdc45d1c0c209c5a2721418ba968e0702e4341c81d9029171407dd2aa9ecc548ed9a4e480d70e17f23f212700071c0926612aba9ac71a1158e0585feba2f431c3b6a7c701ffde0991b97b18bde180e7c6b965fb415aa6fc00ca6d96745872fd918604e3d8e53acca3c3c2b1400b7c69c05c60195f7e040c197a2dfe30e88bf014a226133e38879836181c07d99e00a913381b0c02b5221783b15d521386038b3e5f4f9328045c1140289f79d5cb49eb846860323779d8bc09e376e430211fc0275af5182d62181c1ab9656a56ebdf2fc071248f0ae28f7c917e0427856a57d80dd31f0407f33e9ddd20022cf20817e028dfee38824f1c101f285544f7591e2b182030407cb7a98f5810b040f986713782e1c4cde81e9ba9a139968921ebe52c007a0c4c337f2c56d27196064533de0b157f1b3bf00f34387ef2b9d6b8e83c9a05fd2a8cdefac33ecf402e138ec8a212e1317e04f241a2cbe6cf686f4017b9e09fcdaf83f132e9606ddeae39e8c4e0c0c37cb03234e87509538d52ccea5818d347711204c25dbd02ff75ed8b5b45f6a98825815af475936432ba06fc0c5948b15419a647de806f5d2e88800efa8bd0273f8c3753e5600b74d920439bd823e1193308140cb00fbf35aa6f3a27e57a01834bcdf252184ecbed240b3a295bb45112ef1e81d03878462e2cd315d51c0718dc4851124440de807549a4b2757885aec02e7cfa6f731966d7600dd265d9bb56350829140d5ec6a21f1a5c0d3538e061384dfeb972adae40800be80037800017fffd80002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                       exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7715262712) (instOfNatNat (nat_lit 7715262712))) (@OfNat.ofNat Nat (nat_lit 7716448684) (instOfNatNat (nat_lit 7716448684))) (@OfNat.ofNat Nat (nat_lit 25370555784250836133352020820926646767511543443603177070247525837727188535821496341237779224382720831962131194113239594903337200313850482972083735484906693475619963649349108815583723508824001511991205840995850624792466131088329535215672601712311337947172642660844922235409986240590828053422581715182401880675099933791289681299156500022353172233382399496305881882226847758010337793792048880145074379948958068481638512706412144531412836492699790570335824314601493609910449218859891710078609147155709167550525177177564669950294885445419985533336552227484087451409264269557822415332438691486508289088991747445463490392741225967312831740337268337154477601552156025481260150409351407166819228205693424498799690288022098830510940411730512835171220046351272665219393206756625410607886606425874781731385179633972660257025422414197473653383834048426798254525631246676883075070502532408310176033389886122462832239577115034805521370742169244037806930611537180814162374558040758634032203610462563674880836759102208224292273738144551016260623659252514956085878244132376555102602316326171450923074407101185147762821565272512378372569042774561764876223214398374191207841377464537535226346158281800314782653724040161008983267521461352186897845042809187101265159734047149872668926419971080148919711732626959267069052197165788992839680858723257154435161049318927318612386485506713000182525308991341305552499604523752253276330590579019088242070419259866288530611160007649047883947573490188011057606228635182555371895832842365099963488689096243711811434033249282575654689503987701845121040015654743634633091701742470705616721054059066588134108276872949597042624098082534604452145679674965091844295868715042683064249742742341178825862129181359048907245117491468459424884679127721483288909877056975806212141365642508249271043623648359985953554830311234204564199480430373483593335079965546643390405715057590573683637455325396943926308875015291332896011406756796698099932174801724229352700885700377723306895279862045072554994282532408591000002724975525496722517059117021642128400268923141452261996923521369790486216567517231320195853473281576703410026577643851538054421188695725439910317197387836912274228023965940661146353665) (instOfNatNat (nat_lit 25370555784250836133352020820926646767511543443603177070247525837727188535821496341237779224382720831962131194113239594903337200313850482972083735484906693475619963649349108815583723508824001511991205840995850624792466131088329535215672601712311337947172642660844922235409986240590828053422581715182401880675099933791289681299156500022353172233382399496305881882226847758010337793792048880145074379948958068481638512706412144531412836492699790570335824314601493609910449218859891710078609147155709167550525177177564669950294885445419985533336552227484087451409264269557822415332438691486508289088991747445463490392741225967312831740337268337154477601552156025481260150409351407166819228205693424498799690288022098830510940411730512835171220046351272665219393206756625410607886606425874781731385179633972660257025422414197473653383834048426798254525631246676883075070502532408310176033389886122462832239577115034805521370742169244037806930611537180814162374558040758634032203610462563674880836759102208224292273738144551016260623659252514956085878244132376555102602316326171450923074407101185147762821565272512378372569042774561764876223214398374191207841377464537535226346158281800314782653724040161008983267521461352186897845042809187101265159734047149872668926419971080148919711732626959267069052197165788992839680858723257154435161049318927318612386485506713000182525308991341305552499604523752253276330590579019088242070419259866288530611160007649047883947573490188011057606228635182555371895832842365099963488689096243711811434033249282575654689503987701845121040015654743634633091701742470705616721054059066588134108276872949597042624098082534604452145679674965091844295868715042683064249742742341178825862129181359048907245117491468459424884679127721483288909877056975806212141365642508249271043623648359985953554830311234204564199480430373483593335079965546643390405715057590573683637455325396943926308875015291332896011406756796698099932174801724229352700885700377723306895279862045072554994282532408591000002724975525496722517059117021642128400268923141452261996923521369790486216567517231320195853473281576703410026577643851538054421188695725439910317197387836912274228023965940661146353665)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece291_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece291_q852_oai
