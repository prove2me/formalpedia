-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece656_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:57.213314+00:00
-- url     : https://prove2.me/submissions/95f06330-ae90-44f3-b520-855349f972da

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
private theorem piece656_q852_oai : Chunk 37539803616 37563832736 :=
  certify 0x70b616a80e2e7d2209092029b0b60278604c62b11406c4d4606d3d844ae208149c4b8158d8283d74100aaf9d802622f2171ff9206cea31559c078d1af4020f06e19e3bddf61722810d4113fa50ec76390322f331807cb3c79c41be7810cbb9b61a9f3b61bc100bad4fc15f20adc142b06e1b200c61a39a4009fb2fe00075ffffd5244d0f9d423cd27ef9206ac0f027909e9a4b7adcb031380beda14148410536581b8e5eb7d6d587b386d1c08a50e1c3de07ef1be081c0cc209a572d82fec103fc0ee612e0f9055ef8f9a026ce6efe4b35a5b6bf03ac065132d303be061225807ba1a17ca37d360bd0244b1d79a6f39cf0d16381920bd92f49d507914100ad1bc4cd750086be7a381d92df2548606978dd0c0393a9d95918a59ead90e06a81874b14c17e6620b8f3162f7410c0e0fb13eb920752da4ab850ed35ef40800277ffff3034f228c5b80836786065ba2aa252f9340a5040c3d896fa6ba6b43c7524809254032c61d50fae70c078600d9764f45e06489f796a616de86d407340e2cfb389d15ddccaf08e02dc628f4c6c80330320fa921cf026ce51a29207d64f7014ee72086db470114e86773fb08b7ad61806c84204347d6122883fefa59014bda0b79af53a9b7ef67013e9fcb36e9cad1c004908cc9ec3b84dfa0807ffb0a34a968ad9d511c01c342d8c55698a876040013bffff99bf18b1beb8d6ce5cf240f6b5d89bd42e338cde8e06f87b5968e39e2a63f015c14eb0834e0b7397e9206e1359901089edbbbf039ca0f9da6f6a40be42380f82dfa1bb4785c3900d9dcb2ac42c8923f29a6a20708786eb9985b32f20009dffffe000a1fffff3cd2b1f77083ae5d82079b52da6723ac793b0318439a271dc2bbfec9a580110410fc17da41b19c4902000a1fffffb740dd0f14529481d6380c2ff799a7d33dbb1f91c010056a00fc5aa94b6a8e04ceee40d38bd3c0a74300f0df864336a4eab1e181c3df557ace2ea90ec0d6643ac24482fd32b3a9601f2e2369cf2f6f3702000a5ffffffcec8d3f4bf14cf94865809a0c7e766693a8eec450325bac8ac0d997f73259204695f139ca309078767240e4c1b515e683b56bba281b38ac781f58d4885980cd0362e67d0876a25e0582011deb74276d9f2f48d1409a395b31bfcf41a81894e5efc034c4cae30c0c93988a2bfbe5a1de8100054ffffe9188ea07955efc13d00fdb7326fa0f809ce28a0574bd6581be657bb371408002b8001c800007fff6800017ffff8000b80009 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 37539803616) (instOfNatNat (nat_lit 37539803616))) (@OfNat.ofNat Nat (nat_lit 37563832736) (instOfNatNat (nat_lit 37563832736))) (@OfNat.ofNat Nat (nat_lit 717094228177018829781067005434202672552592458732413872262420191212481213404459751335023288359541382124133622122141996836446124157390823462724315046682783074557430211991004389919231952199722833526840776373746383788114851036426558694906152228793044143058093251555577659493619583224269926741038394944462370821289109314570711398887255885784132812081457184778075594096837780038294579742626952283171567444747055542371588681796628017243226777136853164187176009402421839328652713356647128746668060306272012671768541779747634977247843890621257325262235006152951303626939801234047521249494062680601437501942996387132643573542731976107111811934325863921718444627958289363585063452791162335060166285611939787209364515004087302967534871444420727711937872477591715991692199918765417018279556630164534450773438716068002375072015222442010211574267409048980457101487329371353897856191769142181662314105685937990607260374905655019452218872238345455771654395281573462946056775581437124807383377182811448211586535455151378611485129203612574112497407554317766806794120839314672770574713559979030724696307990466406247047950375198177891497944291723613383031721890478140087516229300713745723359210231128546037167144058196901438023446588010401394597791624949415420883873229784935537836126331204846373638752559551749177901688140438151240865713812076384655897982910610043344053411397936720765248993363371035567950472311330389817164441980722260019393821536351417685291279719992157711262156398361433171852559688261613263579343962525233412099836602359349031700835070886619430067492280821140118383367456366002269172018592618095944135368020865907684571900327880333413360871025423819137489651120948992550064546689264026056568659655683083159155501288317285188399146837830206698657656580156821171945362663517729176480341132360208923084173150818467075825244668919278257386677371977059779271964570516504459978982154580544269460294452804846680820598717987418199552741121140016160151855692186850379295188048894074442032121494783796921314948452255768815415798315331217321140026828264354871765282744963171195931705486095766604619245194012576554513863891357815736673331978860244423367074765699641961776414729) (instOfNatNat (nat_lit 717094228177018829781067005434202672552592458732413872262420191212481213404459751335023288359541382124133622122141996836446124157390823462724315046682783074557430211991004389919231952199722833526840776373746383788114851036426558694906152228793044143058093251555577659493619583224269926741038394944462370821289109314570711398887255885784132812081457184778075594096837780038294579742626952283171567444747055542371588681796628017243226777136853164187176009402421839328652713356647128746668060306272012671768541779747634977247843890621257325262235006152951303626939801234047521249494062680601437501942996387132643573542731976107111811934325863921718444627958289363585063452791162335060166285611939787209364515004087302967534871444420727711937872477591715991692199918765417018279556630164534450773438716068002375072015222442010211574267409048980457101487329371353897856191769142181662314105685937990607260374905655019452218872238345455771654395281573462946056775581437124807383377182811448211586535455151378611485129203612574112497407554317766806794120839314672770574713559979030724696307990466406247047950375198177891497944291723613383031721890478140087516229300713745723359210231128546037167144058196901438023446588010401394597791624949415420883873229784935537836126331204846373638752559551749177901688140438151240865713812076384655897982910610043344053411397936720765248993363371035567950472311330389817164441980722260019393821536351417685291279719992157711262156398361433171852559688261613263579343962525233412099836602359349031700835070886619430067492280821140118383367456366002269172018592618095944135368020865907684571900327880333413360871025423819137489651120948992550064546689264026056568659655683083159155501288317285188399146837830206698657656580156821171945362663517729176480341132360208923084173150818467075825244668919278257386677371977059779271964570516504459978982154580544269460294452804846680820598717987418199552741121140016160151855692186850379295188048894074442032121494783796921314948452255768815415798315331217321140026828264354871765282744963171195931705486095766604619245194012576554513863891357815736673331978860244423367074765699641961776414729)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece656_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece656_q852_oai
