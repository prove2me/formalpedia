-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece613_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:43.51068+00:00
-- url     : https://prove2.me/submissions/85ac728d-b23d-486f-9ff6-de1e4ff439f1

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
private theorem piece613_q852_oai : Chunk 30958351928 30970463028 :=
  certify 0x18003180006c4f99363c61e97ddee3a681c7d5fa56b1e409bdb149031f02e8b1c38897270f920600b7735122019a0cbacb015896bfb4c791cfd448a02237fef8ce11eeb04892402cb6c3ef7edb9e9f678e00d2f624cc2b768d178c701fbe5ab29e2391c68ca3800741b9ef1b9709eefc0fd2dff8149948cc47e0197ffde070c48cedd04081d6f5aff4c34a602081ecf5b82e2f294ad4fc025141edbb275d5aba080177d4eaa84c8ac39dc24d038c19034a575379b5aea580ce23ac0e763b6b53d03fd6f82c92b5f8ad457920473c895d8fa21dc7c8d2404fac5b7eacba707a3964806dc02ba231d8cbeec0c4946abaf5d65469818e076d94f4989248fe8231402691c8f4a5b8f6276011f495c15d818568b7140c79533301902295c8022bd03529edb06ad90c031b87d5ade3e45538f8ce01b6011ca1d894be8446e3e0e96623c15936346b296681ad45d4134d3d6d26c100ed982a50a9fb2892029200aab1733a527509ef040295abf8618f9ae8c201aedae060b987e900537f36ecf440fd962b7803c54b920227af2d6ce3601313f03403dbaa5d45de34bce3803ad8f5a04dca02fbd00d0c1c6a22e5e3de33e2da201b0e8ea8c6a96ddeb71407ae976f548a7c660162ad8d2fd716990048655300a98ed77b7b6b61b1957f2b0d97e5e869040129dbf5aa725865a0c7aaeec81ee0c22e27f5aaadbec849f28d32988cee1b8e005f6b5ad586c53c2f40187f525962e86a8864782a60612ac0f98d77132e81825a15277cff6b270920366007be819aac6000d600012000ce0000b6bc06a0d77f465222e381915b9a3015399948014900ae2d0f6f6f65482407920720695b3bc292467a314068a0f46afae76075386037059d4bb1365bd1d4303e706b15b30a9f8eee565807d51bcb3230a204e41001c19a75afbcca8034b9201778d99d6a45fe89e95cb00cd5c4115ab198bb598920097a49421a27ef0ef40cc038f6131b25a0a418e070593bb10d2199553040107438bd762417dd8ec6680374ad1a9a7bb08b650c00f8daaeb91bc86c085817ea800f2ec6eb7804e2dbbde5774e463912f8b88e481fcf26ee69e5ebc0c0ff311ecc57b5a7c6281c0cdb73c8222b9390005975a7bbc258e555eb9a06a8c768894a4da9c304015f211b7fdee4c46b7a4746c819f3cab507345126ebe2d433b959d39ade67e015c9845cd61bec34800317ffff8002f7fffd7affe12b3741b1d33ce96061fb8416f8509c7853bcb03c4a5a4862d092074f492029fdc9dbce28b06ff09240ed00148dbf2769c40228008b18a6d5a5ac4a770c0731a15b6e0f68d26e080887a0d61c19ad72441015e1f64d3090e25bab5e5802d908f16df00e48cfc01f621f8bc4227781e78e02535fd631bda8053b0033f78a572aedacb118a0776690fb609da8d408002c80003800078000080007800058000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30958351928) (instOfNatNat (nat_lit 30958351928))) (@OfNat.ofNat Nat (nat_lit 30970463028) (instOfNatNat (nat_lit 30970463028))) (@OfNat.ofNat Nat (nat_lit 117898739835855818209409052198864085943042442044027264342116371558778857868510324258812969046281350369266249178649204397627288148331067454693952780035074006381333538328399563435905036288069993439133564862601345411107242675144226248919458927833131925229118595335403252320789203044744474626253537150732064686998639449701011289900841224256366089402599828996928441950092497192681157340658841270055568369975127013672909857947915462170970843712136690954588208271949616924878138898120854585402437836549107089196736573884825622387472559050299702174167451127229689058266094959317219795770282574398828544011048136080621563639608435196787496034017310335364150839297764623385259613329034504796341205113609117736357250828952103264139606639845385665418322872937524041997548243494820892022204184653087330071837615541504983646627857463217720535346719486106646085189407527249263522274660321746833859269349745010984788196959917596056906782109439345810669713421147033196157211159202942135819827511677923654854138877304580455959003918140796062339800753200011261998167245046747055975914443621019218537385006800920668160658596064413303487976574486600176422300969222460452641982237162165741233986669160042861036232843921681958873916636470471119703628219956938891463120985059339852771279069554065366601273260389037080702155459519828677066065801654144091273640996428234221999645949585143822714825092009250210895586172139022628621936862506695687884435969976410776464319586994141433367833468696849021707961556781944492180682544673238632093137524596810298006957972821646953032527190922394059348723983631702004311790865668715402211895167574840398648197116050747059679873025526294573183120709237534954844647197672883975701159592087761358343306608014586466223096366383172474893339080852687372584629483550144578451280983340719431516748186057794103213048950253161119503918851225327237398649536708255444338554357414874246571135322956255288858670053428656252139426187983823505397229679938914210315594814578508442101739417761141757766358400193752775106109884725280299462606216917954120833637507024715755023492925472841226323942129784366857441041017266716239203199978574136778942598766932356029581487221894560912144560901788828526731520358903029978228705207023416616043623639209291011909661704179155567772439400487877635577977027803942531723976530837974146442605579546006077853452164614584000541522374189574283022861309570977069123318868502886398316738805753434062849775379273352225104533529657322750606263633697043906567) (instOfNatNat (nat_lit 117898739835855818209409052198864085943042442044027264342116371558778857868510324258812969046281350369266249178649204397627288148331067454693952780035074006381333538328399563435905036288069993439133564862601345411107242675144226248919458927833131925229118595335403252320789203044744474626253537150732064686998639449701011289900841224256366089402599828996928441950092497192681157340658841270055568369975127013672909857947915462170970843712136690954588208271949616924878138898120854585402437836549107089196736573884825622387472559050299702174167451127229689058266094959317219795770282574398828544011048136080621563639608435196787496034017310335364150839297764623385259613329034504796341205113609117736357250828952103264139606639845385665418322872937524041997548243494820892022204184653087330071837615541504983646627857463217720535346719486106646085189407527249263522274660321746833859269349745010984788196959917596056906782109439345810669713421147033196157211159202942135819827511677923654854138877304580455959003918140796062339800753200011261998167245046747055975914443621019218537385006800920668160658596064413303487976574486600176422300969222460452641982237162165741233986669160042861036232843921681958873916636470471119703628219956938891463120985059339852771279069554065366601273260389037080702155459519828677066065801654144091273640996428234221999645949585143822714825092009250210895586172139022628621936862506695687884435969976410776464319586994141433367833468696849021707961556781944492180682544673238632093137524596810298006957972821646953032527190922394059348723983631702004311790865668715402211895167574840398648197116050747059679873025526294573183120709237534954844647197672883975701159592087761358343306608014586466223096366383172474893339080852687372584629483550144578451280983340719431516748186057794103213048950253161119503918851225327237398649536708255444338554357414874246571135322956255288858670053428656252139426187983823505397229679938914210315594814578508442101739417761141757766358400193752775106109884725280299462606216917954120833637507024715755023492925472841226323942129784366857441041017266716239203199978574136778942598766932356029581487221894560912144560901788828526731520358903029978228705207023416616043623639209291011909661704179155567772439400487877635577977027803942531723976530837974146442605579546006077853452164614584000541522374189574283022861309570977069123318868502886398316738805753434062849775379273352225104533529657322750606263633697043906567)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece613_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece613_q852_oai
