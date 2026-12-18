-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece786_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:52:35.790958+00:00
-- url     : https://prove2.me/submissions/062538e6-9867-4254-87a7-278b0d268809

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
private theorem piece786_q852_oai : Chunk 54053553156 54104010952 :=
  certify 0x4b3e758a65d2f1c72040011c000c27cf1073c63c71d706b24031f2e7bfdf603f13e860055c1b92e22a9444fc302000be00054ebb5cc6cb116bd7240b9a0106973840d089bb3afc700c91ff2911894744e6180c59c1290b5532d96c1011dc773074d625b4af769a01d61852397dd3f1abf02000ba0004c2a7a0978741c5c0d5925817075e6b6f1f2cdbbd01259bfcf5bf488e89679201234a897aafefffd78ccb00fd206656a07486388b9201cb4ba064ed2ede624f2406047a977fc413dcb8628071ea37e5f4a8fd2b1ec90079c13470c608d4e01a38050fc2a89dd3df6c4f0c0d2928b0dd7ee3a85e807648953bf0d9606ec03c091062d0c90c4fb860150300c36d69d5b700feb0f59739b69bd82a2580cd9153cf7a0a3df3d018c7f43fbfe8ed2dd810005b000227112761b6860279fb71c020cd7f9796ba20d1e81000570001e7e2e047f84a0504425e4d0045b097be96cf13e74d9201fa27bacae821ae9833cb00fdb4ed676c6117443592046b26743796dd20bb00e55043d7aad0cae38201a99215ed6a63b4bf0405d4ca4f6b04c79657e07ec25eeaca7a577a7ec702000a6000347a662d9896ee05de1e38068e05c8b200d3a8b391c014a538fee298f5b79a2806de17e6c7992453efc02dfbab530f1b2d857e040013c0005a3e6967015130855673cb004bf9c950f0908fadad920763a99bde0c861b701311db215b203b1496b92040012c0004ea5d75fa1e0a25aa8aacb00cc1ff3f0238c6ac86965806ff8caf836663d8f431c0c720dc36540bb55b07c960016ac756a057aa2ef4080023800062cee221a2fd899c4781960249f88e86716b8f2f7f4b00e3c1767cdc0f8c0078a00c0973892e2918677df2402b339327520fdfe805e48078b4caebd3ed9550fbc900911bcc37950ca774d63807c1f2dbf70f712af871c02846e07ecd3c694ae0802cc464130ed41fe241005ef60184c538e2b1f81239ccc0d8d3f61214172c0d5d953ab02dace997e01124751f8650a402f40b1c16defdd801cc22ae4806d580b2abdc187aec0b1aab9734336fda810004300008d75d15fa33bdd5891c5026b51cbae18e08f27a04000fc0001512cbd7826121453fd72401e97a5e27c3e115b7364807e8cbad790b07724e272c023d9f40a45297d8c78603736318136a4aebc6c3013bd91dcabd05a4fd9f65801fa68ce564a938dbd020007600001b2e10b2b79bb5d183e9201f6021529fbd7c3bd547003db605c5eb76cadc1c9205a02d8973659b1652430341768ef18802021d81f3b1d9ebcfc325eec08001b8000380011800038000b800098000f8000d (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 54053553156) (instOfNatNat (nat_lit 54053553156))) (@OfNat.ofNat Nat (nat_lit 54104010952) (instOfNatNat (nat_lit 54104010952))) (@OfNat.ofNat Nat (nat_lit 70268236500176580808045740218915070580259687996784305401730792969733415898882161250214657719904285543450038787840251073977331588813152051346803488137642757759492091537727493304184882250878515873486646754619150338443924451298300432633544899866542429504806418191107138424114704570591971691377458952168659892992817139031322828985385308578540422295131025579082042397731224129460459714527088219274135049770331267298501542580213659436268874117669033017565007769439825716732401130880147242673346524036340778363386671374402276614710506471921340682813991573754237409504988208156829622360821208152486870828537445874477501718984384531842029337442570463027818497666792050065966903029958526706448106197044053171190369911996833767402714908915070861815619472483695951220888737530055527429322292794001300089970669802659067199875914446547737367701691837154929226161257012598424267989480385854426152545195774370165638003052474519302189171233931825176724491515366968259032401082854586598729350073929384410649042787647193188404343853557190136346791147527888441116550300864626319879607790576807273073002496928766481145270669396213454322454165146361003988934142543756154637556269926213813059007691105368906169762858427829113146075851244678554731106613656472511695810720717437439889316775573002137431457634274668174921335023651759984660282853569240113683718725918918041965084221824524727466921642404285301156740553920274969686072993851324227599409596470385928055911756541383204577826071079579339639672165442976407227415643259740888595305356194023410648871610032442134758850061324454120793674960962985173999597267291847101351941875645971053299663150532838715655402046596411224938742759330623887631663874098364499050984398855077996581271211475882512667261879788802093431462391162558580469194596421266733769769983046814124494040932134221743223630702259260947362798668737354545277531623379615279538263426704655507858969062200945104296158672447221981771735345132138928004986336494089029903623219462261890757108720008120697498089742525113945724704769110985761072147018672742329457027262436044102188067949136278200139459170457096211211909987535487954328962926083352851243989374655072023063330288331746469847485785073455645153825845976433551113623849974386370557881482269158660846815536284698075228274701) (instOfNatNat (nat_lit 70268236500176580808045740218915070580259687996784305401730792969733415898882161250214657719904285543450038787840251073977331588813152051346803488137642757759492091537727493304184882250878515873486646754619150338443924451298300432633544899866542429504806418191107138424114704570591971691377458952168659892992817139031322828985385308578540422295131025579082042397731224129460459714527088219274135049770331267298501542580213659436268874117669033017565007769439825716732401130880147242673346524036340778363386671374402276614710506471921340682813991573754237409504988208156829622360821208152486870828537445874477501718984384531842029337442570463027818497666792050065966903029958526706448106197044053171190369911996833767402714908915070861815619472483695951220888737530055527429322292794001300089970669802659067199875914446547737367701691837154929226161257012598424267989480385854426152545195774370165638003052474519302189171233931825176724491515366968259032401082854586598729350073929384410649042787647193188404343853557190136346791147527888441116550300864626319879607790576807273073002496928766481145270669396213454322454165146361003988934142543756154637556269926213813059007691105368906169762858427829113146075851244678554731106613656472511695810720717437439889316775573002137431457634274668174921335023651759984660282853569240113683718725918918041965084221824524727466921642404285301156740553920274969686072993851324227599409596470385928055911756541383204577826071079579339639672165442976407227415643259740888595305356194023410648871610032442134758850061324454120793674960962985173999597267291847101351941875645971053299663150532838715655402046596411224938742759330623887631663874098364499050984398855077996581271211475882512667261879788802093431462391162558580469194596421266733769769983046814124494040932134221743223630702259260947362798668737354545277531623379615279538263426704655507858969062200945104296158672447221981771735345132138928004986336494089029903623219462261890757108720008120697498089742525113945724704769110985761072147018672742329457027262436044102188067949136278200139459170457096211211909987535487954328962926083352851243989374655072023063330288331746469847485785073455645153825845976433551113623849974386370557881482269158660846815536284698075228274701)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece786_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece786_q852_oai
