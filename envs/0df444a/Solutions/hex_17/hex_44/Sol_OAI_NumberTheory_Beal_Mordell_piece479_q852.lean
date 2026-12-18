-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece479_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:42:05.518293+00:00
-- url     : https://prove2.me/submissions/ed9ad5bb-8aaf-491f-8fca-8caf2c6f901f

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
private theorem piece479_q852_oai : Chunk 19410472032 19416510976 :=
  certify 0xf96f9a8cdcf3c292704011656fd1ce6825a67e024529ff3670a8de98912401a47845e94fd4cb8e2126a603001c2268a37d24e3ee7e06128a330f6417e00c6391b4f7cd71b48a5cb0017bf75e06743d971aa068250fce1a5f6bc14d00e2e9b5bde0b2529d80c0c0e091973dce4dc4001a400010219293287474ce5b80cb01efb5b9a3c726925e78a02860a7018d61e39597470120873015f85ea53f61808de396da8f41c56fc10073854d0d4af5f153c6e581e7d191ed366861d3131c0eeda72816a93d117602b67b94d42d03cb3179b3404951fb20a46fa0617e00f38c27b8e57ce5606960756402cd5b6f4ec56d5a7ec580cb2d097088fe9cc901b68155527df9ce4df800af4bab925769b9d4ce33c00dc3832d12ac07137e00e1ff2858f1d18b6bddc6f5402510ff88d4e3b69c762e602deeee16c0a110c0fcbbb119ea4d640026bffffc34c39431b03a59fdf94b03c2500def974466e1d76580a13500b09ea3222cda52c0c2ed57d3d8723b69e807e296da256651f055549004844784b95e34fbaa8a017279b05b416051fcd3240d873def0707fb1ad1f8e05238336b5ded2d6c7d14077a16e7f794723e3ee2809e8517f1b3308828151c0c6947524917e93b1238e03548835d9e01f8c5551402ccbedec23fd1b0daa281214c5224c9b9b7aed0c0172ac4a7b3a209afa081a9607ae34d92101d4103410635b0326112720214a6b604b336b368764b01ff7843f97806a3478a3815201230eaa48df73d01cd76f379f1e8c48bc09201c6c0ecf8572e5a2f40efc183d4e008e8076a2808385370c8041520ec087faba38977fc9a807c06077d662355ac385f3c038244df2e64de9f0f20c616c80c4722eb36c7be8dbd60dd68a3bc3180e60964808ecc08781111f233e3bf0f5c0f38655c96e2c187453d6f4ef1e95c66b4100edeeba958274569d80171238d112ff40318b1c0c5ec1f5e82cadd31e8092d6659a6f58457c6d9da05900666abe4e64d6a571e1411977febaa146c00d4b035ede362887f59a092df1b8d58ef9638dfd3402598b4a19560fc90968e017d66c63802ef6153f009b9049937ba4cc01886ea20403354b97dfc04d383fe3f81bef2ebdfc15aa6805c19d969d44ab22aae77d0622d44638a939e01b6cad9e8054d1bb98b2402e18d9ae87dbb99f61e6daae062a00849cdbc9736ecda8f2cf28ea022c641ca781e8b23c0c1d02bb48004b7fffd2aaa3c909a2eec1fe75960449ed077640a6b8365c700c9e4a678f42e73720116f01d1e3d5e6fbb01145196d5e513adc1923817be7a07dec73b8dc0800497fffaee29525e18755e51b28e02e9879c93effe52d791240d5e4c0757ac210adf5e4818d4400a26e4141dc9d1c0b35aafcf70d93036e8603b0454363b5a91963d1407459a4007187c4a3b6281f04b227208005ca4e2d2c05ce89115cc968b4e7e044764393c26db09cf408004680017800047fffe80005800038000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                             exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 19410472032) (instOfNatNat (nat_lit 19410472032))) (@OfNat.ofNat Nat (nat_lit 19416510976) (instOfNatNat (nat_lit 19416510976))) (@OfNat.ofNat Nat (nat_lit 135307627912921363996365785762803351608686286897524734128509692617912025952438800398550865334645664393175014783336416896267868506873819120694242854406193931350931931559463480034339425383774951552111128924452622471859395508068076478074251254585437618799452455009851925533834560120290929889687443927034780728846474063163153477600591242260700064183018482251786139144098058622274584722300678096155392080906647595786440610665690290910379746408469962892850057422143892639820814330561347588947363035306068901977170889055742072619235619561303094019165501852228263226960649603936570144229207627686984845085272024711418111279555286908242649716614693625732158168163820055966848532260062480129375682052109938285079029206299509844227530442666854712227458943761764964408093821731565820064029922940563941269768886371931601799905018860791565952557654590286158318810427075896517990670186716300981367758373624708232942059583376036331778631178132261386219645503658702864840916155598443164195449415525732529767704951940096410031153022740134856566080084399405471675235610582136559051578224311819413503808439408820524863166136433310834613918790719119177847114677591838299894178917487237835683059888805354686806018864932016143671625933137411057236321454910389289565369614107895156481322301144604383221595299076717440195739430854690697304969041067047287352824534883687356359075053855940447852736592993334617643382617071148288281540629936547586116106554046108222383905253982541824034201863124889251461618046781251477465055019192777287139138045204813543115005544755509838099482259288847460304416631153738391025613982700246456961257110954675229343324905591222559489552192487647693167341014480392381267870215196678429417619032772026632677341769950879640415783366472427612319662205624598872241302552433744632132875225179114604476667018256205030610490836515542777733021270641014864676762500520988459218301807429080805488298974186828726093370404873901987509755337646702564207967541333928999225717145235295035740029245863717274342472285031495749098873383384344300418884748191704689341467189479048274877844228902524156486127997544751378844754090004388916920829085441518929538381077374429083935109500822443074207234165645558071674621848305177654457413671796182019140358925742015623988639524393065046872797637563426560628872825435515733161829225382411742318765120629314725120393762421466523063156372134137718170822504231724319098223457506675749295045614899428437372740370116634336630376060696121796346922620777524728420983378967271734118620510492427107800224904113285859432374375475264880644) (instOfNatNat (nat_lit 135307627912921363996365785762803351608686286897524734128509692617912025952438800398550865334645664393175014783336416896267868506873819120694242854406193931350931931559463480034339425383774951552111128924452622471859395508068076478074251254585437618799452455009851925533834560120290929889687443927034780728846474063163153477600591242260700064183018482251786139144098058622274584722300678096155392080906647595786440610665690290910379746408469962892850057422143892639820814330561347588947363035306068901977170889055742072619235619561303094019165501852228263226960649603936570144229207627686984845085272024711418111279555286908242649716614693625732158168163820055966848532260062480129375682052109938285079029206299509844227530442666854712227458943761764964408093821731565820064029922940563941269768886371931601799905018860791565952557654590286158318810427075896517990670186716300981367758373624708232942059583376036331778631178132261386219645503658702864840916155598443164195449415525732529767704951940096410031153022740134856566080084399405471675235610582136559051578224311819413503808439408820524863166136433310834613918790719119177847114677591838299894178917487237835683059888805354686806018864932016143671625933137411057236321454910389289565369614107895156481322301144604383221595299076717440195739430854690697304969041067047287352824534883687356359075053855940447852736592993334617643382617071148288281540629936547586116106554046108222383905253982541824034201863124889251461618046781251477465055019192777287139138045204813543115005544755509838099482259288847460304416631153738391025613982700246456961257110954675229343324905591222559489552192487647693167341014480392381267870215196678429417619032772026632677341769950879640415783366472427612319662205624598872241302552433744632132875225179114604476667018256205030610490836515542777733021270641014864676762500520988459218301807429080805488298974186828726093370404873901987509755337646702564207967541333928999225717145235295035740029245863717274342472285031495749098873383384344300418884748191704689341467189479048274877844228902524156486127997544751378844754090004388916920829085441518929538381077374429083935109500822443074207234165645558071674621848305177654457413671796182019140358925742015623988639524393065046872797637563426560628872825435515733161829225382411742318765120629314725120393762421466523063156372134137718170822504231724319098223457506675749295045614899428437372740370116634336630376060696121796346922620777524728420983378967271734118620510492427107800224904113285859432374375475264880644)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece479_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece479_q852_oai
