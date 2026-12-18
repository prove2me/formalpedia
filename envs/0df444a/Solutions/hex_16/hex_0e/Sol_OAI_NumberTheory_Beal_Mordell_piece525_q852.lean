-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece525_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:43:21.96362+00:00
-- url     : https://prove2.me/submissions/385c7bc8-516f-4eea-89c8-1bb716e31607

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
private theorem piece525_q852_oai : Chunk 23145772732 23151221460 :=
  certify 0xe1b6b4156c68ee88ec300dd5e77b7966177898207555be3aa3f3e62cbf0135dcd47c93656dc7a015d7c6e2f2e5120e355cb033aabe946034a3ad382015542493969736c27e54b037c0e903402b0c085f8063ae5a3903075dfea71c0e33f7db0f239fb2c48605cd2af23187661464714034e4a05ac47bf1f50f8e016959589d3cb5d05bf00dd6fb56aa8021a7204a4d8d1e43b79bae403fa35042bc26889de813160b8a1e2aa02c84100d6ef041761b0c9720400113fff86d55ac716af176b64c94b03225e2636b2e2a0da042581d155404bd46c1ca6674902c881ccad81dd7cbde181b44c30bb387c0a916092c03d7bf246a451cdb96699603dba888e5f2f8fc845d240c26c254607ad8bc7db8e0540c735082092eb4d17240c0024b3fa4b0fa2f92280eb1b957af5075001191c0724b6f9539ff0263808e00c306fdbb8c62424f400c70854c8133039f208053ddfa9467620cdbd0172aa228b920caf8a8207c8f5e2a3dec1cb5f0408cb64a87509033706080692aae90176d43b2fc0f54a82fd8b09aebdab526818497858ab0a9889a55acd01e34b3fce7b3d5ee1f80e5fa1a27bdc02ef5d74903089a7e10d2d69c9d819d1080c1d7c83de3594900b923435cb9338c95f81716726ff17f8b839035efb9bd9c9bff527a0521ed3fd0d3015f73f14074197b64fb285c302081f14a47a88e1d208b0b04d80a64fd9295a05c8d5e9140c9cc75a91f6f21a7ba0ed8ab6c0b3fe8090c0b6689dfd88bf9660762d24a6c4997593b03a093bd945eb6c6a01ac463300783cebf7b140ce0ea9adb285c56a7e010c43c0c6c16a0ce40d38998ef6d2dc5358b8e00d2adf139a5adf67f11408126075b1ac5a06e00129a699115097be77140dc7fb96e0f224545e8047d4fed5cbdd64b814500404841f0b01999b806ecd3256712224b901129f6b56db8e6a57a01b9e0761db4da2aa7f470024543aee4a46d710163804369005540b18539033ebd3c823ba8b191f0920151e668a1e05835d6cf4b015f1d48a6446ce217a04001a3fff70f7c1a39696a700f050cb03f97dcf586175d05cfb6580f8ee530fdbfd3cd2c100b56186a3b29a1f479be580dafb8b79789350610e4903439964b4c8282b5078a077635994da1182be3b1401f2e0c2e609c0ff966281d37cb203bfb35d5990c022bc7917264f89f4e0815de55c13c3c6cc9170c01f8f6e44b0479cd1606481a699ca024165a8aa74b2c0db1cebf5027cf5bacb8e0795589241aec36d40d099790cd4066f0e3e8e05c044317ef31a85bf71403536988cc73d494de818c6d0fad199b6393d007bfca5a400754811f80fd934bdd8f6b093903242ebf71f7901d9af4920115184858818b7703f0091495a29ea7713fb8ca9a06858b4e89b02d5e93f007248e6b3a7cc7c8c663813bc8f5be83cbaa9bd0370c3eb98492897dd81101cdc311f0fc6c0826cd02000cdfffb33fc64e6371681963842581aa67961ae9b15e8e3c52c093058ad132d418d9ee28063ff63fd25ec57111f1c0e2d00608c426cef908601d5f524f907252a7ee3240afcb09edb99b4d63a08e0259d5664e1ee8109d040bb62ee26e10a4553c8606981666d4533bb91dc303127c2b4303aa5e8aa181ce3b2a8939733f4ec0449f35d5ee9e70147e00cbf3006de763c3d4834b0205c8c4fdea3471b7a064a2ca610947118765b934080033800137fffb7fff680005800038000780005 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 23145772732) (instOfNatNat (nat_lit 23145772732))) (@OfNat.ofNat Nat (nat_lit 23151221460) (instOfNatNat (nat_lit 23151221460))) (@OfNat.ofNat Nat (nat_lit 11478241204122698851103713594495239166682861312161625985543562563180863217793398424643638260166790438332025088639065692240335853635120794092078522129049561525770994174441496241097393475647262527979055377688744848063861451339765813762946043455480479811993700856006538564177023772277408336007505207878077102326995958980193046838749376366371484625958514824825883511726783290779154508702959246425065185890080678469525418451865306290672466781538940699497150944215991827213162529999303230158816017217379968366491763652230512028138170544925198688391283086730360990208086336479227604589067796946656778705646651816180664191086466540476531525685826985104167446799361831576368519488115271185367939167118344095896171038070436344475841064118644174487538671436969359756498230743092096661856488371068485898803833389775895680573325608428087487339727103489343172608081669835252189877884930120295276155093028672616655417940307144471486399417792638142272852987157143100570833461249310457450915938598130691597076808813255960394512235655445618340157949150449600848175770422896155142856222977469773517044007413510771222345828161646142481470863825286576896022639801767492460787499795763690033929670643040139574449845541596652041871376421011127325260633106366076259121673129634141399423279149244325111659384565939211404645707146631901567147914838819297426006935595183982826206013999115120405951971331982928498159586591735874152047371864031594334507971918380792178842717036146160156411063899514095841817116844910143972644550142128193152157644436751199996445703567050260832046217001727386966927960992861292403066889990868374145901432833258124662807483864092242920704421426604502317635143753111265064162733293927894948861685980825830076679641641551553047879205680702357096965326517435808896540979304620012009485602336149058423071468570842129773483798990001203239736040897488058022547252682992700070047459127565809532889254548688052575103904806698409043564256178200250577464165216237362274504990710711648464342434644268668372712352583089449243499286326729658475230538931316830984134750104025991182182103080997374572939887543006519607349461946490314780695110608325345548931622135765521924317056928887951946587110837823125130931040298676559627583968532833151782973994471399411860533575201207061254143240047041791498658002899969721524652179475614684214378774533967868607350872648642912100362456856240986996928651297370679232616710886709331070523120840777926378276940223438361673285046925045801128445859096405954504602412346613937597845448215154317931517383951818364072393359511328575782210594749043423086635516763934376854884689952592731438290066370816340686518052097056334179937172711692539457166519673906540728332328750556803410788368679074663119413217293053561053381126467922051743229419342684989650677448684336841681859340769119169971194565911972303724606889749412490732777514555868857899484955594436310557164860400339547456836663534136275979469600514700006529996719106373371655880709) (instOfNatNat (nat_lit 11478241204122698851103713594495239166682861312161625985543562563180863217793398424643638260166790438332025088639065692240335853635120794092078522129049561525770994174441496241097393475647262527979055377688744848063861451339765813762946043455480479811993700856006538564177023772277408336007505207878077102326995958980193046838749376366371484625958514824825883511726783290779154508702959246425065185890080678469525418451865306290672466781538940699497150944215991827213162529999303230158816017217379968366491763652230512028138170544925198688391283086730360990208086336479227604589067796946656778705646651816180664191086466540476531525685826985104167446799361831576368519488115271185367939167118344095896171038070436344475841064118644174487538671436969359756498230743092096661856488371068485898803833389775895680573325608428087487339727103489343172608081669835252189877884930120295276155093028672616655417940307144471486399417792638142272852987157143100570833461249310457450915938598130691597076808813255960394512235655445618340157949150449600848175770422896155142856222977469773517044007413510771222345828161646142481470863825286576896022639801767492460787499795763690033929670643040139574449845541596652041871376421011127325260633106366076259121673129634141399423279149244325111659384565939211404645707146631901567147914838819297426006935595183982826206013999115120405951971331982928498159586591735874152047371864031594334507971918380792178842717036146160156411063899514095841817116844910143972644550142128193152157644436751199996445703567050260832046217001727386966927960992861292403066889990868374145901432833258124662807483864092242920704421426604502317635143753111265064162733293927894948861685980825830076679641641551553047879205680702357096965326517435808896540979304620012009485602336149058423071468570842129773483798990001203239736040897488058022547252682992700070047459127565809532889254548688052575103904806698409043564256178200250577464165216237362274504990710711648464342434644268668372712352583089449243499286326729658475230538931316830984134750104025991182182103080997374572939887543006519607349461946490314780695110608325345548931622135765521924317056928887951946587110837823125130931040298676559627583968532833151782973994471399411860533575201207061254143240047041791498658002899969721524652179475614684214378774533967868607350872648642912100362456856240986996928651297370679232616710886709331070523120840777926378276940223438361673285046925045801128445859096405954504602412346613937597845448215154317931517383951818364072393359511328575782210594749043423086635516763934376854884689952592731438290066370816340686518052097056334179937172711692539457166519673906540728332328750556803410788368679074663119413217293053561053381126467922051743229419342684989650677448684336841681859340769119169971194565911972303724606889749412490732777514555868857899484955594436310557164860400339547456836663534136275979469600514700006529996719106373371655880709)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece525_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece525_q852_oai
