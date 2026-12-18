-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece508_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:03.70242+00:00
-- url     : https://prove2.me/submissions/e1a29dd3-a85d-4ef0-9e82-f77703f5f6ba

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
private theorem piece508_q852_oai : Chunk 22860151420 22863773740 :=
  certify 0xe19a91c594288da323dcb030011934021ec6775f818af273ce69e57de2fc04c900bd90950394de8077b80c35dfb946ccc100817a4d2f97f1357201c8f549030e07830531408d9105bcb7d0316e00a4900d2f300032dfd1402d2cdc8a4d4390a618601dfe68eaf118345bb4ed1354029a90195c327d16de67bc8fbd6812eff9f7e33403f98252d66fc156a6080081e926153973a2cf4c900145c91efd3e044f46c11e9805cb17d37d888b0f498644a426842029646381926105362feb1060fc03e932c6cb8975781ee6c00ae0032a264298188c3a27404e10e6a2af3c76280dc582f37f75f46dc01c229d8aad81fe5459e4803e30814aaa2db0d32c80b2922739e0198201177bdd62cecf0b013f2f6d700ad4aba61aec961db1d879d3f68fd32a2c30032d7da459bd5115d801c43a16245bd4f3d75e2d101c312ff23a93f61b837e65c1d92601aedc300d953dd1c61517dde89b75dee67f4cbec700c85ca2f59db7e848e8c3d76d80469526fc296e98cbcf8cd073714497c9f95f927e9810b324dc436eab7e1546ed6104623a5c5459e07a75e8e4481d25aef4010706a24995b0854b917e9ae019da4dccf4e3730e3b2a7699f0643abebd2d64806f90eaaa2a9ad800197fffe124b5706f3751a1c5859601090d75eb6aaca465064b009d74950f3010e2798a92070bb6a4100ab333dd53240cee035aa33762b86e080635f9539e0a5b0205d1c0c5d08fe3c1636e56e8606a994897373e6f345f14061d7d57dbd1dc11c81b33d9db94d1512b14100644be1cc40fb5e438206adc8b369f68eb023f00e1be6c63bf9a640df818c05e5af5fd41e73d0317c92e91007b026b8204870889f4614656e4071c9360e047a24e85be4800410198600d26d48fc027963d1f8f1d1a0b3e726813b79a859d5dcdb3900a306f1f4d843c0f4b8a07cbb51a37d8f2db6f0758418eb357fa9baf892013e71d4c4300a6f8b0400e6eb464c678188f582b7a6069b35073055b7b2ef363b18149462241618a068d4a92e130210b3b0072073e409efdec7f5fd2781c1a9e3157141b0d863864245b837a93db579a022ccd934db404d2d3f0094771e3fbd4ee8162439a00eb9f7115b42aed085cecbce998fc75718a0119dbc2c3535871bb008f32935e54d6690b199201d69e90dddecb2f8003e7fffdf528929ca1a3f07d43e4807ce816b27c439066918cd032adf2444791faf8b596581404963b9f988350360c90307fde87f27da7771719201dfd06bdc06ca0def40c33f53c84d874378296481fcf2cd8ff2fa17d04c502413722f172e08d0db092065358ff8dec12f173b140c95faca3b943f456e424806115c5da7f1607fbd0307a596830ad1d3ed763807d2ad29e97b1f783ac5015617228d99d7c429618194c71698d579518bd006af763dbab0a0f146181e6c25b0340f09c13c103bd9f40940a98ba4df818e7ea47eabbfced7b0c0ec799fa34941d5027e07ab90ecb43992c40023489b0d1ebdd45e81eb561129bb233f21ac72c039ee72c9c826ef564ba4814a14c9875cb071e3d00f46b903169848f71e339a027569fcfe9023412f40c7cb797c0f0d23417e01474911975058c3c20f240d104c01865da136e015dec19f4b9aabe1b040395c93de9da9f4bab7105fae06706f325d84ca32ff641a6f82e21792fb18a06fdf1c3a3eabf14bb00e61e35f6f293d9da61813f2fd983a3cc288efc042f1c04de8c322042c69e88193212dd33cac35b8f4aad4790703a79df138a071a0c63c4f485eea0bbcb0045d4fd2593dd6503d6ada2016b13a65b06dac3d7a56f02bf49ae0dde8051982ccee5dc51e4e9ad34c0f37f26e867fbb5a772f45449dc3471b00f0c06afca05e3f1529376009bcbd2175783cd253953440c1dc32512d756721544a54904713f7c76dcd031376974bff92d9c0218068b22cfec209b0a4daf3b0d9033ed49a39387a79979f8f89c58c8df1a89552ad5440e53f4dba7eaf186c1980298b9017062730c015ffd3d887eb556fa7106881964daa49407464eebd8003e80006800007fffc80003800018000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 22860151420) (instOfNatNat (nat_lit 22860151420))) (@OfNat.ofNat Nat (nat_lit 22863773740) (instOfNatNat (nat_lit 22863773740))) (@OfNat.ofNat Nat (nat_lit 1089570948226016225179669443443154134409516312651042155935682642858328872240666534420623820030697938025611578071564760585456572765984748597631202533081413074601910404236108235826435296121072814318664811476477662157731415945230938752726188184870001672926921652045905518829733646206583563331831260380375396051438491156383438069586961703668896178692163835019795411456747238832163103129339375056247132173294140875097355132662389065270481197067906012811591522434443142014469709856608883293574410100591178886209627353517198825909493718138970830081092506851741779167865656234239093075316968676423231851493119099609452654804919328429487267421719058815924034628482365347563993449564640762497253179385441892396419380069742679525723009618302597221461992009237092009231883780688092072317808275714066117079114999365184874346250709977009024316120200353565747732443381931967032353974636251571488278758998555725511277103884691471419040118129845950030086457473779013149431833044893644611942689680132450550270708943606160163247182988353482139277671796351448428221393732018297111517160310311925032504064065226623487907584060269131385815601917349810493980426258564739823132813351761587433193892037474078021904308153232958288522388847214208229106443684739650155894088350086586881574428961728122014631847159314999897642011716515994932473967160030510113431327467817106941421232895292340641431304802531310455226345947065879357776840028150272925910675656066694841120366418375243301982100429788634914818127933175687525842260823517475288802350109555879727766453301195948001878123680541293171677810272891819911874710966186865423594594570863907959842883105758310245220201647823448498641588317603044463640128903818385157591529699392136217490838876287698880127035485141584517565394658532764816440574175274962509380987568665954501250350286287386361355392516071981111149327841713555358863686784517682134229981394712499722731529579138802388594157422401515599078569058410283979998516040462726222247565317673957433868976418986904687808782248844614895840705730304513323698013221755297276023277511087734504325666877293683972716302846290978179802452275817949668559819681885954605005114498500903259534839153065133973519766359818984402882961252267132483569367007496718891634565162954016790600607069017144858166579778335800385234404666244682035899489478787662331566467298369293805828012488433108249919046978845697372338450545764388005652238942012372472890724688203598036619474755996372701776853884421672010147584996125381666905102184713108570652868271402432911548011081942472664798619962192243543106011649311284801797936992102293450551118652385710335537697846738460042034272445392807816253526877805087871546515497648168845598706147705409471676990503750156000794959340924258041446336829951666109024904800144134039582096167036273353835407078021114756724827545986747551087064848555581515961891292055195131384135733139930966090941850773963492176310941937924616398559393845865139969017534998314144473478646001562376483773787777554551679747204934183179461946297124871136711732974711041209022340981490327816766384456953904341378072125703734761007405219274807889440305497829812047247363232296798104735511160790468910645284498346797817698655255750014274871898836820537089811372178499760803880545324219654525154590192929679279212128708663987012070716187952797839698380916254937352920285917936521957138670458287788925837896132931990601586929373782311488739091272503140714479811544902913498184294469507477507083920369778142150766900486707955586366491784448094611205635631064045676364562437) (instOfNatNat (nat_lit 1089570948226016225179669443443154134409516312651042155935682642858328872240666534420623820030697938025611578071564760585456572765984748597631202533081413074601910404236108235826435296121072814318664811476477662157731415945230938752726188184870001672926921652045905518829733646206583563331831260380375396051438491156383438069586961703668896178692163835019795411456747238832163103129339375056247132173294140875097355132662389065270481197067906012811591522434443142014469709856608883293574410100591178886209627353517198825909493718138970830081092506851741779167865656234239093075316968676423231851493119099609452654804919328429487267421719058815924034628482365347563993449564640762497253179385441892396419380069742679525723009618302597221461992009237092009231883780688092072317808275714066117079114999365184874346250709977009024316120200353565747732443381931967032353974636251571488278758998555725511277103884691471419040118129845950030086457473779013149431833044893644611942689680132450550270708943606160163247182988353482139277671796351448428221393732018297111517160310311925032504064065226623487907584060269131385815601917349810493980426258564739823132813351761587433193892037474078021904308153232958288522388847214208229106443684739650155894088350086586881574428961728122014631847159314999897642011716515994932473967160030510113431327467817106941421232895292340641431304802531310455226345947065879357776840028150272925910675656066694841120366418375243301982100429788634914818127933175687525842260823517475288802350109555879727766453301195948001878123680541293171677810272891819911874710966186865423594594570863907959842883105758310245220201647823448498641588317603044463640128903818385157591529699392136217490838876287698880127035485141584517565394658532764816440574175274962509380987568665954501250350286287386361355392516071981111149327841713555358863686784517682134229981394712499722731529579138802388594157422401515599078569058410283979998516040462726222247565317673957433868976418986904687808782248844614895840705730304513323698013221755297276023277511087734504325666877293683972716302846290978179802452275817949668559819681885954605005114498500903259534839153065133973519766359818984402882961252267132483569367007496718891634565162954016790600607069017144858166579778335800385234404666244682035899489478787662331566467298369293805828012488433108249919046978845697372338450545764388005652238942012372472890724688203598036619474755996372701776853884421672010147584996125381666905102184713108570652868271402432911548011081942472664798619962192243543106011649311284801797936992102293450551118652385710335537697846738460042034272445392807816253526877805087871546515497648168845598706147705409471676990503750156000794959340924258041446336829951666109024904800144134039582096167036273353835407078021114756724827545986747551087064848555581515961891292055195131384135733139930966090941850773963492176310941937924616398559393845865139969017534998314144473478646001562376483773787777554551679747204934183179461946297124871136711732974711041209022340981490327816766384456953904341378072125703734761007405219274807889440305497829812047247363232296798104735511160790468910645284498346797817698655255750014274871898836820537089811372178499760803880545324219654525154590192929679279212128708663987012070716187952797839698380916254937352920285917936521957138670458287788925837896132931990601586929373782311488739091272503140714479811544902913498184294469507477507083920369778142150766900486707955586366491784448094611205635631064045676364562437)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece508_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece508_q852_oai
