-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece450_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:40:43.906828+00:00
-- url     : https://prove2.me/submissions/4400b972-4280-46b0-8eab-943e7c81c09c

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
private theorem piece450_q852_oai : Chunk 18954563248 18961989800 :=
  certify 0x18dca81b4ccb6dd397e06d1b8a3c929c43667b1401de5a61691884c88e0806c160c0c1118de3eef9bb0590264118158e272829d7c1ef7c17d6ebef20ea5b2c065ab8925954d840013bffff6c00d62dae940e813d2cb00e6a8a5ded62a71f0c792040324d970d2540cd74c7037ce9e391f614b7f86e3805f44555df4d9a001ed1c018ae932ee049348ba860541508b1aea3e1717040290735eebf63624f6081e3fca1cef58d0be5e71c0d84952bc30f822e3246481af58d11f179966cbd030ddabab245d116a02582153b2b7346d4067a2fda3653aaeb1a860104fa8ca36fee3ef403725d70321970045c8f43971ee4c77c07d84f5114053cb0184a525c20ee0c4ddf8095c7bb26e17db20bd034a5ba2ea93c4a357a020303018080c0c0602030200131ffff6b9e400027dfdb8f746a581b718be59563bb1022f1c0840e4171e6022cdb34b960301776c4ae0a98f6ef470146f0328f3a0ecbc0c638050f0b0b40e3e8f1fac503bbfbe0f7b2638ba021807d158cad222217fafc0aa4e79b7b27702c07e01ee00c1c396e92d4ea43a1d6408fda6b26c0a93cdc7f4af21cec59a62f5530c030ddea3397ea828fa080778e6fb74d528d65e28df4c0d9ea7c721a4111a7b895e66ba68a021280b1c0394f9abc0f847d77601939d4f0a2b2adf73f031de15ab5e8995287f27016be7ec071f7e441c22ea435f5b4bf9a5cd732e9c0044f6992b802924c7a38d5c30dbd288d4b11f4c63a1a55ce681d6026551bc73d0f0c10331abfd66712ef008b787eab06e9e55d558138df2589de9180c347291b32b0fe899ba605148fcfa3425826e3dde5cbc7c5f938fe16fb49c87bb217dec24a97f7c71a0c63435d9e669d61f0bd678044b85b219035b0d20012dffff3b113833a691c73b036381180bc7eae47c7ac2dc50359e6ea99f0012aec08a00d8697e3680e88b02c300ff7d2f2e6d56bc3f8203d1c994b5fb2615e1e47030d3e813596bad981ce32eb70d6a446eb51c9008a1b5e9d0e3b09600b545eb81ef1d219c88dacfe3e8f12b06a21d04a16e581d10994b35f57bd74fc0cb3beb0ca0ddcc751d366c338167c521f99089d8a634ae0edcedadebce13f99e062c2c6234febc32d7843c51ca20dd5673f59207804d5e925b78ddfd49b0d22fe42b39e1e16c88859cd7586f73751567df35a09fbb44062712e1301355dc0025bfffe70b373b7a12c7cdcc68cb013ec3ded55de8995a4d9201c3c69738eea62fb2f140d4fd5a96be6c51e4de281899bb4ce969fe998fc0ea8dfb46f1e27dbb15e4815a7739eef86cfc8bd036f98bf32af1ada9f8202f924585ceb90d510c1240d0e92839117e33fa6081cec628f5f80b8515879cd030cc9b6bf1ddcefa282073a12682435cd34a42c7ce7b7722eebc00645a93db5758fab297790de336e97b9a95403b80fabd9b9f39a7700096ffff7580722a50686033f615cd03578e5af9836ea922b8a0512abf527b7009f89f3cb03bd922a369879080998a001a9511e3013f8632432408004c800417fffe7fff780002800008000680004 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 18954563248) (instOfNatNat (nat_lit 18954563248))) (@OfNat.ofNat Nat (nat_lit 18961989800) (instOfNatNat (nat_lit 18961989800))) (@OfNat.ofNat Nat (nat_lit 1887890449679023395196064599313822123348623011129356139348979251579969777479515919186636461004544336554464974327447591561422709627505297549884260100870996423221902053651602435225992656924173599938811259352005743180816923250790709160589953928719644593601991113027456441132055939841591642285160386050672795232507449647648499979337002886192026359811015941214378835000270347384376187363515495590860169365966778722983960538275452322195525790599415510070229060074200489499164529701558467254368415012393538926173322672563413893941214729899782389398692923751873342999441561472725952747597379196684815974536556375522610831750846155193056106432870440922760794922215877484883811852590733248079924439435463721372609861173640525279298918150741184148870868697534784404696779707681222660333662507768069783241291000728422782141854506849001076752283159338178189371328131557624459270951827597175764336750694341036268968115492853657505295486718541552314661800047552604957647857706196356244474583818976770919171236915811846587706710858243738640198804625092151928621122016327934172542260837569082029485618296639764964529772741235132261081871036468873847017315526621147842803376769219104655164903194207962199068864308843102643896405064523722543885637543839221348948402840665860249101646037421420244237544789632613549216838768560725450350723228177654127185399488118799015823750601569503461392855424881255791248405368662441619338354304483041243486003698062937048801239077281394074689972506925911721908236844148527282985245721561909297269791670442315937788131052297004191763815016826371994867842856069623234945184207126840992433900627524871867399591890533225656515057750622992776387246782983768169570981465680403756423653881095764169650996409023981375082201687438388210161387601700019418729395143588412616891202760519342361411897781339660380825403052679270463184923106958916898978862259893579522442960593804059864178436246142208625668934190505384346542269710549028628915704614482995553595361609287641057368414054455524040524474239457063486644323148689054527473754708130045251472327042982629482867038939598073402503418160118375634768747249143857778280693765889279424749966819694059153148611839888409340421760091339806797283447432189317221923305816462385422281810041571308158573934573988991902265846176426112095540525856833300045502213719358407469040686799658204545981811021283175868265682811044538392636162460746414623925467962918161796615558460423039745519778435900536633925985581587812280407703765407866320946292679686816566515774748288740036377873607466150335212643519141071314995435790406546471176901594831903453906920683309978047527105538217484650500944123725665194843937701892) (instOfNatNat (nat_lit 1887890449679023395196064599313822123348623011129356139348979251579969777479515919186636461004544336554464974327447591561422709627505297549884260100870996423221902053651602435225992656924173599938811259352005743180816923250790709160589953928719644593601991113027456441132055939841591642285160386050672795232507449647648499979337002886192026359811015941214378835000270347384376187363515495590860169365966778722983960538275452322195525790599415510070229060074200489499164529701558467254368415012393538926173322672563413893941214729899782389398692923751873342999441561472725952747597379196684815974536556375522610831750846155193056106432870440922760794922215877484883811852590733248079924439435463721372609861173640525279298918150741184148870868697534784404696779707681222660333662507768069783241291000728422782141854506849001076752283159338178189371328131557624459270951827597175764336750694341036268968115492853657505295486718541552314661800047552604957647857706196356244474583818976770919171236915811846587706710858243738640198804625092151928621122016327934172542260837569082029485618296639764964529772741235132261081871036468873847017315526621147842803376769219104655164903194207962199068864308843102643896405064523722543885637543839221348948402840665860249101646037421420244237544789632613549216838768560725450350723228177654127185399488118799015823750601569503461392855424881255791248405368662441619338354304483041243486003698062937048801239077281394074689972506925911721908236844148527282985245721561909297269791670442315937788131052297004191763815016826371994867842856069623234945184207126840992433900627524871867399591890533225656515057750622992776387246782983768169570981465680403756423653881095764169650996409023981375082201687438388210161387601700019418729395143588412616891202760519342361411897781339660380825403052679270463184923106958916898978862259893579522442960593804059864178436246142208625668934190505384346542269710549028628915704614482995553595361609287641057368414054455524040524474239457063486644323148689054527473754708130045251472327042982629482867038939598073402503418160118375634768747249143857778280693765889279424749966819694059153148611839888409340421760091339806797283447432189317221923305816462385422281810041571308158573934573988991902265846176426112095540525856833300045502213719358407469040686799658204545981811021283175868265682811044538392636162460746414623925467962918161796615558460423039745519778435900536633925985581587812280407703765407866320946292679686816566515774748288740036377873607466150335212643519141071314995435790406546471176901594831903453906920683309978047527105538217484650500944123725665194843937701892)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece450_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece450_q852_oai
