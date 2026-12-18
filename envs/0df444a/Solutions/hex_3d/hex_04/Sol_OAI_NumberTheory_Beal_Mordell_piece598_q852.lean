-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece598_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:46:03.215517+00:00
-- url     : https://prove2.me/submissions/c310cbbf-8d58-4c12-8062-317a4d4fb2b3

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
private theorem piece598_q852_oai : Chunk 30504538464 30521387085 :=
  certify 0x6000c60000ab5e983de77a32798f39206f0071c346632ecf3dc701b5275cb75b5809ae9125807975a0b123197dc37972c01d84b4eb250f9473e080424db9c10195106ec0f09d4dc3011ecb57e18e049c8dcf1dc0e440bb027617e8ca21a1798e8e3812d891cd9e685211ac4503849c439e7d09e6aa618033c5389ab0b9012d50c01e11f9e51efd5c5060819e829fa4fc0e16ab69d4d00b2d2692d4148277b8d39a01d77e95a0d9fef537040d046d6f18076ee5e238e027edd8694652af00be0aaf036a8d2038119200ead547e506ae61ef40cd5d301e2aec7d70986009c6e5f0b22e09cbb01c53f8f2d681becba5638134e5295221085f6b7c501d662aa30425fcdb8164b19691ef9def4c50c0d74558c616316eb21a7a68185aacf23185ad2c0c1005ec5046f98d8f4ce69c94a2d819d7708de14d0b0fddaf1d3ac473a8e60d8a0599fceb8d3594552f403b19651d33c0c45adc8e01b45fea976198756f403a7f5aeae1ab3b40bb9792a818f6c36822d0b1b4e0129f87587c1e0c63618037a31c2934e22cc03e6db6e450a3897f2b0e681c0254878e87fb0d8b866e6c97a025f190899a010002ca812fc33e6f403c20ac2c9b1aa26f11767466e80b49f13727f4feadbf115a450b328466ec509d9e066e04845608d2c33fe7ef7783e04d4397e01de74fdd3e1370696305b44023a73e1a648a165f4001940000c0018c000010862aaf0ea851824d1cb030843010923f4e93f1e6580949259618c3e958cc8c903105496945301d977b8a06a51b0c0813fcde4831400f445cedf95ed3637e00c803016280edb19e4273406ee343c8a75289bf7e05bb23a26d7d89150f334b03180a6ae27f05bc551d9203b2e471e45443faddfc7002b0b7f0f125c897201268d9b28a2a587cbf140a773b347f1effe275e28037e721e534ea9025d94cd012029a9d69093a3636180498f5049ff39563a2aab7e590163c5bc2046c4f5b7cb77f841aa221bde35d1cd00bbfd3c6a360756a001624682814a4641a7140ab173ae24e5a9717601ce8aff958d24a205fc7032ee52f0f3f596b72006debb3c60958e059b319d300e3b7786a36cf61cf81f57e5272e87e4bf00f14149322dcc1a4a97541bb2014fb34f8b87825b6ee000c1ffffe000bdffffb0a99cb604092a2bc3079a011af8f220d8a4d84df72407a5ffdff620571e46659601e8339a00629444eb93240256e88fc13840267f18e006ea5f923266b05fb040412c3ffbedc47911886068341b3908d83e187c3035bf1872294fe958df800d654a22a8799b500daf1846a11ed7e354e3818b20946b37503a0ec0812fa30462663b59cf5960316cddbe309fc1833040254cf598bd8a851ceaee5dae07081ac200e0b34ee3c874881c4f78437cce86010b7196e1d6f4eb70038ae8ff64d95b27350c7a20138370c1ea04fb2e2000b9ffff2000b5fffee3dfa6eeb8c2bffc74b65813f6909bd7c55c52c5a32c08ed6b3f6dbe8f34266280fcabe35b888f8a7c78c9016b76cf1c369071824c92019a4516864a88d2015f2408002c80020800047fffb80004800028000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30504538464) (instOfNatNat (nat_lit 30504538464))) (@OfNat.ofNat Nat (nat_lit 30521387085) (instOfNatNat (nat_lit 30521387085))) (@OfNat.ofNat Nat (nat_lit 635047315616110615488060094551691389363173720162188457872895803372630766092186278108995408156730642838254654269619505676711800077653711833699877938187505595386022922634030769486808166142339596988151922837833816976276709455083863799798827080395665580920324086596699602391343155243543224168820966392172321651722885762241961435645993899617697039327754077553133744238526752359502487758412797288668976293800547139492584297336793661289912945667181811387576898893412794566515554932636155745011883989179548853710638512112064332703622832913151984131211816874669303251223454201588641446523264948503587812980530344930574409738394351023175305239698952625929885772025281716014000401044218173200205497801630662208500633730763362503633689021437496432639352717931944313790936159639689526468132949245519607974388015999578206200598012992167351365044201362171625222948307664751021467558263180275186313574772101478029578902068152928879268152523870993835034946284578512593921219330784256469730023424736727206216757863044466776466929334740797391047709380930244358627119298085280391686217427537847758725747613870295095381767303749979217508752572223637664841425368153861726272406849438509900931933030776124806839613620983734487795671504446392910836471789710412642196250062678799014029839182647184491947444234189092967899863423348131664686924266105753369710953873423549999986642719844964715553503839220456440114301450210355679007976357021828059000975763425628665133643929593281777214299207599397244151126961970138804512377262036651767041194729694226537566121285046272288995031137939054112224502624591679483865074179715074578541919659515007153586641883468283358338273366578308269126879485021711067253807152371107287000638431569821530891484933985102937323986273590858645825826034918562195911746177141285618701993113595470517258900406254862185375773979831983058273828890523987164373493907020333179487750486432400390428216069344843810345636383417129617334830997383581932257123374284646562324425408780808315536066549762082256143317140735955778388841834434052606517718215942639371216205597542012623331916918824186165361619562836162015455901206730715113152241828428302875719380544829591394789141539035584152075632573420093906423029248195444371237828194910365998386954273086231523767076589979550704860936121754621516125085822802247664413745664864074955545318896220062830004080334456543902132692437134635026226906963849194876089593664941340184565637986377359707555871409184707369873853118445609604201843782957372419520612347831326234044393906615589922709525255467082686192662579870191557605617386642218465967279611419793366952296268152108889385861905370175410879913066997361635812015902618518070432686492865353114834376171686723591) (instOfNatNat (nat_lit 635047315616110615488060094551691389363173720162188457872895803372630766092186278108995408156730642838254654269619505676711800077653711833699877938187505595386022922634030769486808166142339596988151922837833816976276709455083863799798827080395665580920324086596699602391343155243543224168820966392172321651722885762241961435645993899617697039327754077553133744238526752359502487758412797288668976293800547139492584297336793661289912945667181811387576898893412794566515554932636155745011883989179548853710638512112064332703622832913151984131211816874669303251223454201588641446523264948503587812980530344930574409738394351023175305239698952625929885772025281716014000401044218173200205497801630662208500633730763362503633689021437496432639352717931944313790936159639689526468132949245519607974388015999578206200598012992167351365044201362171625222948307664751021467558263180275186313574772101478029578902068152928879268152523870993835034946284578512593921219330784256469730023424736727206216757863044466776466929334740797391047709380930244358627119298085280391686217427537847758725747613870295095381767303749979217508752572223637664841425368153861726272406849438509900931933030776124806839613620983734487795671504446392910836471789710412642196250062678799014029839182647184491947444234189092967899863423348131664686924266105753369710953873423549999986642719844964715553503839220456440114301450210355679007976357021828059000975763425628665133643929593281777214299207599397244151126961970138804512377262036651767041194729694226537566121285046272288995031137939054112224502624591679483865074179715074578541919659515007153586641883468283358338273366578308269126879485021711067253807152371107287000638431569821530891484933985102937323986273590858645825826034918562195911746177141285618701993113595470517258900406254862185375773979831983058273828890523987164373493907020333179487750486432400390428216069344843810345636383417129617334830997383581932257123374284646562324425408780808315536066549762082256143317140735955778388841834434052606517718215942639371216205597542012623331916918824186165361619562836162015455901206730715113152241828428302875719380544829591394789141539035584152075632573420093906423029248195444371237828194910365998386954273086231523767076589979550704860936121754621516125085822802247664413745664864074955545318896220062830004080334456543902132692437134635026226906963849194876089593664941340184565637986377359707555871409184707369873853118445609604201843782957372419520612347831326234044393906615589922709525255467082686192662579870191557605617386642218465967279611419793366952296268152108889385861905370175410879913066997361635812015902618518070432686492865353114834376171686723591)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece598_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece598_q852_oai
