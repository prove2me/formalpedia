-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece639_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:12.011918+00:00
-- url     : https://prove2.me/submissions/ee2e271b-5e33-45ff-9ca3-fe73bd3f57e1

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
private theorem piece639_q852_oai : Chunk 34482000000 34534989576 :=
  certify 0x128a6ac6c5ca4091c805d47cce4a0c4e6616c500655744f9f1b995436180f9d6d9484b35929370c0d5f88b18801c0b4ba628100022fffdbe4b3c64ecb8a3c2b78b2c096bd3687f8c1a79996280a0025f1ceff127bd30c043763f5faa39dfdc81a3b52b96a3d5a24730c0cba468dd2e6c21017e025cfcf616d3d2073b040d0ec91cd4dfb0d1966281b400be70437d83c82c5033067017e260de030f8a019ea4af968bcd8ba14c7037bfb83da47e1009782022747483733c78c3b0403e56b9eaae1588dc81df448ec2db74b492fc0800217ffec3c1b4f29f7b5ffb8368e06819d470b0a758eed5b240c46f7000e8cf3f494f6480eeff03bec687d7cf50c0d3c1f2b6481bcbe9a98e00f3db480eb095f5a10c7033874844a03d43f84ee38037a7597160ae9c029c500ae4e97d93b21671fd8a0524ed049bc937d957bc70200089fffa8e810f3cff1d3aa9cc6e58065a281b1de2a4d9ec4c90368f21aa059ab87ece181b198cec06bef4391545036611dc10612d12c642381a23d8ce7344779ba01c90117671a1b92729c018206030376f6b5bc21de17fdf8040c18c1c2916d79bd01edadc28afedafe3308a064350ecb33b6a440bac703b05154c2fef84fc15e380021a3dcbe0237a2d911c0ae62554a39e593254b8e00a98d3f96e6d89db84300be8d0cb52cd27b1e499202ca7e18ebb3d4bfac5ecb020008dfffa0918c72f69a8cf8f8563805bc1794421f219d9afc90272759d0223dec146f6381ec28ab5a2d1a4eeecc501d84ad32dfe4752d89292019e251edeed3e746720cb00ef62f06133b77c2733658100048fffcfdd95d887aa39eda57052c0c2c7b53dd6de898a0c64800d4f450d74e48826c04903293a4ec2b78c7e22c6e58062a312f74cadcbfbd011de9fa72ccab6bd018a06f6f46ac27a3273eec30086b0ddb8759ed4cee6381e0422a31f505b95e77c901018180c0c06077618ed8fcd7e8b9967240df7190ec4dee757eb689602daec07ff818b3368f140800257fff52429b44bf23213de6c8e008247df2cdcefd4925f240cf3e9477a2a47254338e01016f7be671e99d1ff14012e9e114ec6185814f24810004cffffbc9f9951678e937d81d4901fd7e8f8ce4ac6a213e38002d89b8394ebc2a670c0adad71b51d07c645058e07605ea658d216f7244b240027c719af6d020fc6081a65bd3f951c38642c100c93b1a19998469edcaf9a04001440001ebae0f64d20da61634c7036344c93e54d8e959fa658058cd7bee9dc0f828844902bd022ea33f8137df4e381dca6a81978e90f42b51c08002a80008d77a74bf493fcce03d6481819cfb8172757e6f09c902c92b3acc2b256baa1ae5804e8eed54581b702fd772c08002c8000de13e65e52c7e0efbb7c9604001740008f49ed902db0e59a3f0408003080016800338001a7fff87ffea80022800218001b8001980006800038000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34482000000) (instOfNatNat (nat_lit 34482000000))) (@OfNat.ofNat Nat (nat_lit 34534989576) (instOfNatNat (nat_lit 34534989576))) (@OfNat.ofNat Nat (nat_lit 28187061726732785940944861187933420133399840976593731811890654512320936478388434024746988868834263206981769983422533286439410646829840603292824554958203067045740716965546856014003250857564790656161056397857001999763639107994812544332451135731996987540220179235769231823645235696343955883669222790689668085629222021405926246789822870347476122171023191148772463224769842980878697631366842083788768409408142250297357658339623470916012843186459045016444256505972147509233164521069533623727969696755488503291497204175753379112387382602790968616355841588938108433424582127498266433638232427877968329976499898906738118422149261892299923145055326426470237939732572831647411712141714085882194733877910049505641710066158394908718728997343457049270398374477705131836874022639964492687533227483442859753448545739260575414496525215046624414464842327551844431347133002427223058119893736549131873417111175903129875367379080668082185360638570548398228192544357519102859222137644113733236194049444366900434357726032871218600535834162507723268716438808007602689385518567602846506138619948555771529221560113749345065963404268134221096721482245750573022927835965576304262225641250265797527849616932066262588177511182055592592523380821081806577005448580425448679483119653919706599973622655707215611219534050859781187913727188806151608624817204289691384365420350971974628620194756118928427800136301893865353685947217540442802386667867294596067761307478882943501211113292545045564281102173341145479105565533723086976466160728869957014304926513180308144765973320121042092484810327874681329250024851445926653160308683733970684677406647354851971646266162576885707212912146009450758064633379492894812485357405753134838179931907758611146194609808245387827171359026635611205772848696461855780332751361347842116831522862082006043920418586115918004799286704644357874255482222166275488764149541100330112870744551091700170734112860935903375471241758883484144183349834250533563290912927244869579019372655405516758268662163058866839211228370781002496255589080723432089258574647050952682332585333362496317757279534303950369502945329554130870742000863071786952686862733899962988467502807675058033614906115845082576804512364510238843094601531077133196834841546272869826098289279314388582018590143649194836143783676982581911203115358527402248454302017317452389505745723492020372581208696397097750454644667889298324104049536949267313613138487739653954874430789200536639813196908984567916443114030458453212126427003580898282345132132440814504718630920) (instOfNatNat (nat_lit 28187061726732785940944861187933420133399840976593731811890654512320936478388434024746988868834263206981769983422533286439410646829840603292824554958203067045740716965546856014003250857564790656161056397857001999763639107994812544332451135731996987540220179235769231823645235696343955883669222790689668085629222021405926246789822870347476122171023191148772463224769842980878697631366842083788768409408142250297357658339623470916012843186459045016444256505972147509233164521069533623727969696755488503291497204175753379112387382602790968616355841588938108433424582127498266433638232427877968329976499898906738118422149261892299923145055326426470237939732572831647411712141714085882194733877910049505641710066158394908718728997343457049270398374477705131836874022639964492687533227483442859753448545739260575414496525215046624414464842327551844431347133002427223058119893736549131873417111175903129875367379080668082185360638570548398228192544357519102859222137644113733236194049444366900434357726032871218600535834162507723268716438808007602689385518567602846506138619948555771529221560113749345065963404268134221096721482245750573022927835965576304262225641250265797527849616932066262588177511182055592592523380821081806577005448580425448679483119653919706599973622655707215611219534050859781187913727188806151608624817204289691384365420350971974628620194756118928427800136301893865353685947217540442802386667867294596067761307478882943501211113292545045564281102173341145479105565533723086976466160728869957014304926513180308144765973320121042092484810327874681329250024851445926653160308683733970684677406647354851971646266162576885707212912146009450758064633379492894812485357405753134838179931907758611146194609808245387827171359026635611205772848696461855780332751361347842116831522862082006043920418586115918004799286704644357874255482222166275488764149541100330112870744551091700170734112860935903375471241758883484144183349834250533563290912927244869579019372655405516758268662163058866839211228370781002496255589080723432089258574647050952682332585333362496317757279534303950369502945329554130870742000863071786952686862733899962988467502807675058033614906115845082576804512364510238843094601531077133196834841546272869826098289279314388582018590143649194836143783676982581911203115358527402248454302017317452389505745723492020372581208696397097750454644667889298324104049536949267313613138487739653954874430789200536639813196908984567916443114030458453212126427003580898282345132132440814504718630920)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece639_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece639_q852_oai
