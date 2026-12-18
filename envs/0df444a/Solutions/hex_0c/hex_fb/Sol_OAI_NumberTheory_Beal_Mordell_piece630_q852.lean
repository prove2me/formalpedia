-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece630_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:47:02.825906+00:00
-- url     : https://prove2.me/submissions/7ade5f00-b60d-4cf7-983c-b65e3e4b8edc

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
private theorem piece630_q852_oai : Chunk 34112907024 34131763272 :=
  certify 0x109ce9d9c6f04e698786000adadcb1c748549bcb6a5540003b847aaeb1856dec0007400019922b53c4cab3271c2f240c85d9c28203d2a4ae2281db006fbef004f93c131c02ea87cbc365a6855ac8e0717adf2b0c68ba58f4033e80003bac515b852280fa69b5fd77cfd2c4b31c02a4fa6b537013c0982281a59b721d4991540efc057206c375b15b821e80768397ad8628737ac1035595f98e4fe11980a0c05060283014180a0c050604795112f3c7ee23ce11402cab30a301fd8b41e80e2b3102afc560ddd54501b63edaf04a220872070acaa408153b0b63f004bae3a9901537b55dff3298074276f9ca06b0cbcd40e42b2dc092d96afb6681ad44814112b72a6bd00e970305fa4b456cea8920036ce5762ab4c543b02000ba0000d2030334d7504c5e7e392059ce356d9b8e3fb7ed14028926658082a3c18aca4804603abcf154c58e16c50013781beaeb0e4f1882072d3d1f18b3fb5651ac702678cf3f173b5f82c9638023961a7cad25468ec0047ec2bdbf4efda8004b5cb259b1fbe6ec0a993a0aba5c789b7604367879010bf63a45c3002e381f1c9c47000b3e36e96d8027e6f6db3e1b5e6ebfc47c08653115c8e442d96011bfaeadd774fb7130408002e80002f215d30bc646d7bbb54960111f14f909e2ffb6d6470231d77d4b66b3f5f2b2381e3008f17914a0c20fb1c0052d84bba0cbc3a07e01fe0d9bc00ee5986704009ebcf6b43e89d53e080945437e7082fa91cfc0e5532e5e13542a71e80d5441e7f6ee44258fc0643b3e16c834b4822080f3d3c01fddacf21e3c92c0e2cd1ce94b55fdc2eba48060c13723eb1e4f2ec037768fe0a6c93fb760283014180a0c05060283014178a0c0505e0791de344a2302421544b0058bf9bd42a3b1b95f802ab81340b6b0831e76f114c0c83db0b01412056dc81f0f9ce6f6b03c544300b658ef642e7219805c7680d4f50649246ec4d03e3a1fec0254861b40016c000084f9ff0afbce416d943024c36c102e498413ed2381c46ea0a263506f93a11c0c39d4f97bdd907bde8037bea2e401207de1d2c9009d43ab4a3a78d5ed8b9201fdb077a36a51187e97cb000c22a64ad9c3777203146f517b336dca2f4028eeb0885d0ada5c806a31626788b31e955c5008746186a319616a06c58c48143e3f0f4633240882ca348cf5575b57e04001640000ca34cf0a11d3274d7c30355bb2e86ab4d7bc758920505c53028cf2faa47a4703181afcc267d06a4b3c920435ca2f08c4b2105b247009762bf83919dbc130392052c57a674ce90aa3b04700d66ad0b435770bdd80531ad7daa3aa0a5310c0830cb647e3f88324486004df94e14421d52290400e37f36bdbf000686c2480d489804eb2194c0ec0c08b61771bc129d53628013e79bffab630b3900d00af02729a976a0143f36ff3aadb096597aa5303d22d751253d177d65db6f1b68792904545038230c5011252a8fb8204001640000296b32b17bfa00db9514096020c1558feee798b8e062787d1905aaf562f040e53716d7e7b78a7be6281f7a57ca1bd9d1d46fc03b9deb59abd5e3aaca28080e9c2aa5ebd49933cc90091bf02ac34f1d7c7a06661094f256a7b1af40d3e46eb5ec29edc23bb668059478acbb9f1d40cb0c0af2f02e0ebb186600dc5e28c6a32bb0db0401b8bc518d465761b6081c46bd8c040395b5004cb57c4dcfcb76c40d92048667e003c6a338002b7ffffd43dac933ca21381e228184961b0b9d18576a74490320dce610c27e5f2d1238180dd422230a31ce0591c0e1d19cebd1918971e807ad51ba7b7e9620a5cc90273603f5cfe08762882381afebbf8ae0b4eb838d1c08002a80019800077fffe80003800018000a80008 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 34112907024) (instOfNatNat (nat_lit 34112907024))) (@OfNat.ofNat Nat (nat_lit 34131763272) (instOfNatNat (nat_lit 34131763272))) (@OfNat.ofNat Nat (nat_lit 1512169405268742355818043589582592171623207782548939180297174336451316110633741235548661476039102741577872555690626378325038050513485179502671680654185193714255637195834796582459222963069347451263163741632863427107343680742055924338074204070824930489460805349359276298263617802008107853496643501609082263697486330330982915268487429709005172600193641365832939020844275903126491516557010272421176762870258907237939750404876880104780154058023338598251863273278316404004712014086876868918344949625753643743057437457677608506232569958682687698403672849763457518330090273629460413869852455612099711133120589628079775258446478104843984286386178386773169855791363542243003502749321639815209100659175546943594409413464250351415541127303777336628346635837652686522344267094413303893074048625859786396884137384659861296485512484976956206597637502012836247722975129105267665390925498887368205955085945435981525565444104498437624736847763054016577521797436636295055029946226348528268974254907978692386977282393598873070374225172913839052381996350434862128313486013523836230175273390626801993073487538185037320957249573880739348006310048982118371776673478410536528533272510186026032227434293968236676498025277066219459019436399409372908053136558989781126871846785519376003193465233782215925446587020592300076719227477448434988432666427966496487580224059963904916974932360683186698679106251775789492021412766119480362254124805071971052982347765905231202139949428407040787983995982229842733944613226916773219108570149891121920394890367539528781870961027339910990633174210883544246283256461310162183294943395958894500825340996139511338924071976950404191904061164899563128428501051855378011754929276967561240794851941778069995554269620659481953799498350628520628881625115082995715274218237608027300314887685334972892852098038989815660776640956224233616940959079998557414991531055969662629700984941058001364093975857118036156027148888557802753180916657800360928058358059250782197880043848905192601815660262694621662477192295295633455355202160516986136784536154822603110022429256964953799066039021184807096419891966961806284114236229044458659364565803113318528504353073130831532298809655851362275599996502552575733110994240596330269349275597986468951118479861503062902497097785081263398425354811722170932412267367228665595721009182709646265770292089144844398361964250377523483036179360448840516801351952792499897465623867449236707368137156195143069321361492274947678435708003460361606542120044876059380170987497531766027256955131649669712213053220656422350643578858731714406881510647975573909931948571779230979856346034334659375839991960548459680462237514550257006100269450850449963904270101587778421543433784603681881549599487372466237257029602605689609859784628621164825222460172132938784563083579101555864428732046360205358054713504288938974535734680906453670153895634672739326267569122803182457019158334324961352128644535141645671698856351126281476490497187856283190562281668189329771628276558435629785944064900866053092853772795421139911557221159041133119359962843384300584736580632643745609622164459719359227491246350675202420845247424153590756623124103921024355963566458656334944137324236869210500316840641982911479816) (instOfNatNat (nat_lit 1512169405268742355818043589582592171623207782548939180297174336451316110633741235548661476039102741577872555690626378325038050513485179502671680654185193714255637195834796582459222963069347451263163741632863427107343680742055924338074204070824930489460805349359276298263617802008107853496643501609082263697486330330982915268487429709005172600193641365832939020844275903126491516557010272421176762870258907237939750404876880104780154058023338598251863273278316404004712014086876868918344949625753643743057437457677608506232569958682687698403672849763457518330090273629460413869852455612099711133120589628079775258446478104843984286386178386773169855791363542243003502749321639815209100659175546943594409413464250351415541127303777336628346635837652686522344267094413303893074048625859786396884137384659861296485512484976956206597637502012836247722975129105267665390925498887368205955085945435981525565444104498437624736847763054016577521797436636295055029946226348528268974254907978692386977282393598873070374225172913839052381996350434862128313486013523836230175273390626801993073487538185037320957249573880739348006310048982118371776673478410536528533272510186026032227434293968236676498025277066219459019436399409372908053136558989781126871846785519376003193465233782215925446587020592300076719227477448434988432666427966496487580224059963904916974932360683186698679106251775789492021412766119480362254124805071971052982347765905231202139949428407040787983995982229842733944613226916773219108570149891121920394890367539528781870961027339910990633174210883544246283256461310162183294943395958894500825340996139511338924071976950404191904061164899563128428501051855378011754929276967561240794851941778069995554269620659481953799498350628520628881625115082995715274218237608027300314887685334972892852098038989815660776640956224233616940959079998557414991531055969662629700984941058001364093975857118036156027148888557802753180916657800360928058358059250782197880043848905192601815660262694621662477192295295633455355202160516986136784536154822603110022429256964953799066039021184807096419891966961806284114236229044458659364565803113318528504353073130831532298809655851362275599996502552575733110994240596330269349275597986468951118479861503062902497097785081263398425354811722170932412267367228665595721009182709646265770292089144844398361964250377523483036179360448840516801351952792499897465623867449236707368137156195143069321361492274947678435708003460361606542120044876059380170987497531766027256955131649669712213053220656422350643578858731714406881510647975573909931948571779230979856346034334659375839991960548459680462237514550257006100269450850449963904270101587778421543433784603681881549599487372466237257029602605689609859784628621164825222460172132938784563083579101555864428732046360205358054713504288938974535734680906453670153895634672739326267569122803182457019158334324961352128644535141645671698856351126281476490497187856283190562281668189329771628276558435629785944064900866053092853772795421139911557221159041133119359962843384300584736580632643745609622164459719359227491246350675202420845247424153590756623124103921024355963566458656334944137324236869210500316840641982911479816)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece630_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece630_q852_oai
