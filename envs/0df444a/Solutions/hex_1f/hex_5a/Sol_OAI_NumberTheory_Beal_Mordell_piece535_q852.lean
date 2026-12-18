-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece535_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:57.46188+00:00
-- url     : https://prove2.me/submissions/9ffadf85-f0c6-4bbd-84c1-07027daabdad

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
private theorem piece535_q852_oai : Chunk 23267783077 23283943856 :=
  certify 0x3288d1df6d9f480f1d84902d2ce3f4598916494099202b893e391c87f0932714014e3efabc5b2daae58606245f5005d961a2e403f3eea2a98ac51289919600f42e6b67a5a917069ecb036c3cbbe606c7b1dfee380321c2a3f2f1208232b1c0de04a591aabb9cdc81aaa4978d7a3e0e401f32c0977e7a2aab83a6cb418e01ea124fe3a96ea1cc4f2408b545fd7dfb568274e280eec2a90ac7e2e28fc772c05ed9b49dd9a692a5de28103d409887049bb97d71c01a642bd6d39d9ac5208111eb79812dd4c3cec332c01a0e11b7cc42465eaa19600928961947dd4548db1407fff77ffd6800327ffebe1857719576d316688e481ad04d4f0336b5c8702b2c0824bc03bb1f622767860628ba02e7f030e72f4052aac96cf41efc5aa96481c32f0453d6d02cd79b1c0d06bbd30114db3ee5ee481b1e7a3154cbf8f43971c084bfe2ed4a860413e0818143c7593d85fcebd0125ffe4e948c0e35d80e456422b53ed107bd00864bd893201bddb81c461eda6c1a5633dab1c0510b178d29cd0e5f0f8e06c4fbe58c20660628c30336a6609268149a57a055089d8dea737f9b29f2403c35cfea482674aa8e281ba291f6fc5d880342b1c0353c3bdb4cfa170aae280f24c616db48e3a21c4b2c0406002d83c58d28f7fae40d2c144331381a2e36080bf10390b74b93de3b0c0365f63b3353a8c2d4164813a76e51a295991dd55c9005e53f83640b67cf78f92014cb35acdc9695cd5b2cb02000d1fffd6000d5ffff48c5e974ab0fcbc90719205707cf1a4b23c2be2a14b01b387de476fcf38df3a381822ee5fec1a8633cdb32c02710e6c0b40d2e94438e06b6882201527c13dfbc7035eaa7d43129eb9b918a07ddd9fa41694708df71407b24e28d20bdebade81b774ae96727fa76a471c0e61330ec91252fe3918e01d5b36ed9ca262dfb7140eff1342da8991676a2e481923aae8424129322f0c90390d56e583c4fea3ad99205e66b15b472e3abf58ccb009b0e33f189f9542d363818e2bfd9ab89f1b631b92c08003780004800398000af8e7c99a11ef5ecd63e481ad048762930b6df42e72c0e8cac1dda3b920ff7b8e062134298f43f6acf403cb0377581e8dc32e3f0dcd92062422fc55b8716bbfc30271fb2cf57e734f1338a06b26e722190be28186b2404c098a3d83148705e81b7150b63a31f617acc503165fd52fa28feb765ee58030f8f63d8ed23b62ac5002532921424ffde4e14e581000790001f0007f0002bbd319835ffe02eb2bed2c08b67d64cc54e77f72081df5840e8fefbcb4ee832c0c2657f2c01c4e1be89e481ec2f469b7ae8ea6ef64902d6d81134f7a4ce6dbe3818de0714f9e126e8bdc50346c8fccdecb3723df592034a1f6c28e2c2844f0c703c267b463f8819c7e0d92039a5f1bfd709858ddb1cb023e4b4c531d7a9e7da82580c14362b3f9cc6b4d50c0800418001a800448002a7fff37ffe880006800048000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23267783077) (instOfNatNat (nat_lit 23267783077))) (@OfNat.ofNat Nat (nat_lit 23283943856) (instOfNatNat (nat_lit 23283943856))) (@OfNat.ofNat Nat (nat_lit 398906350895573511840065958686499441885078744083500021888706612543072351743828163488023808549420750693684460925127244055285762462432495207216848518336623987029173154193013369737118906057156941880804077425916913526673573472089051729191127212478508991991259895785763488315673926568019144047349782638621609298034047093964813812025929988122391790117891534868853629043584263217397811737096480084261931711837315804132948624098476936846849508075617339631509381500929407716985954803924640280918352411314735506944965661058934673560700508625111253003082745721666296446841629389145240524796537065571018623079888701350004348182226356309966993570064745579608404911826243134745202478514647230607485346209653984785663604140460933392184560396950623228873285476362500754558754881570988896965958608612421703862851819809595085428698913533913138000403095415218793103866349537227239342484435640007040922153611897676963938438910093083706249950677324244190042028904298817325146475593398365783280231018820992502360903997856538430185097438524809044857584102262087078822424353600240019603298395032223349287274538067736469527134141364012996769855613686225799490333392293526465211026383492240248539655580522835204111699110291934525138409147260054753388281330327533129171493387306701270623414403135411247240209406920114111023975622117397222393930423218495078353267037492454870148201396977642743940814664837865895033557355089818989679787722337772660003091279822335935161184883338298545978340175834854456681463252404220158365674657225244473272320654640441570200571634437916443146622350980081904537785460058089597896768548033147248849439183205065818843681387828148489206874737788734371926670785758823602926605785351015479857751969091040343595409256970098255996171777924174117534495513074059562998594649706353055485449768920457761141710193765199760273218894887774157713974594851209908833305629098482075791984578919709785694632210080003919949713360925829454198940338617271725783633869777935004911074421447883568058834746852869929855748855099519266286374161000322786774301560689079668067879381646915967130152354579763330079445488850661758542684596133846176949028973163072342967272620700838223687587038704378548684561975125868690031833432552361689063817962401374389104847718418353125624502658503607242777080996497436559130601047103413824512021422124465652402902246918661961355184256353223146138056187641922419973917550538359299428974627069749736751032681918678639280855567576089967231299662668586845244588512827227288639912454794597703729814370606730687185142351733912439029760005) (instOfNatNat (nat_lit 398906350895573511840065958686499441885078744083500021888706612543072351743828163488023808549420750693684460925127244055285762462432495207216848518336623987029173154193013369737118906057156941880804077425916913526673573472089051729191127212478508991991259895785763488315673926568019144047349782638621609298034047093964813812025929988122391790117891534868853629043584263217397811737096480084261931711837315804132948624098476936846849508075617339631509381500929407716985954803924640280918352411314735506944965661058934673560700508625111253003082745721666296446841629389145240524796537065571018623079888701350004348182226356309966993570064745579608404911826243134745202478514647230607485346209653984785663604140460933392184560396950623228873285476362500754558754881570988896965958608612421703862851819809595085428698913533913138000403095415218793103866349537227239342484435640007040922153611897676963938438910093083706249950677324244190042028904298817325146475593398365783280231018820992502360903997856538430185097438524809044857584102262087078822424353600240019603298395032223349287274538067736469527134141364012996769855613686225799490333392293526465211026383492240248539655580522835204111699110291934525138409147260054753388281330327533129171493387306701270623414403135411247240209406920114111023975622117397222393930423218495078353267037492454870148201396977642743940814664837865895033557355089818989679787722337772660003091279822335935161184883338298545978340175834854456681463252404220158365674657225244473272320654640441570200571634437916443146622350980081904537785460058089597896768548033147248849439183205065818843681387828148489206874737788734371926670785758823602926605785351015479857751969091040343595409256970098255996171777924174117534495513074059562998594649706353055485449768920457761141710193765199760273218894887774157713974594851209908833305629098482075791984578919709785694632210080003919949713360925829454198940338617271725783633869777935004911074421447883568058834746852869929855748855099519266286374161000322786774301560689079668067879381646915967130152354579763330079445488850661758542684596133846176949028973163072342967272620700838223687587038704378548684561975125868690031833432552361689063817962401374389104847718418353125624502658503607242777080996497436559130601047103413824512021422124465652402902246918661961355184256353223146138056187641922419973917550538359299428974627069749736751032681918678639280855567576089967231299662668586845244588512827227288639912454794597703729814370606730687185142351733912439029760005)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece535_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece535_q852_oai
