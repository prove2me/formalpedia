-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece306_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:35:45.307502+00:00
-- url     : https://prove2.me/submissions/99c04981-b806-4c95-a834-6c06fd45aa3d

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
private theorem piece306_q852_oai : Chunk 7728530796 7729786264 :=
  certify 0xf64ef63bfd2766ae023240dcdb8fc5d89911df04d960173c4968501ff908042cb0198611ff6fd718f58c2a5806f70a8f7e8e40d2da71c0747eb5f7d3399c36ba1a680c25241356a54c7da21acd01cd8a629b9527f9b99259a029ce0f7da7335f3e7fb4b0261acb007cde60af0376580e1bf4edef6345b362cecd02d637cac033b4440bbe920043f76cb9f7a5cc4523240522188aebf2faf417f648120f07ca48cc0de8680c9018662f5dafe6f2b6a72e580aacbfa3d5eb2860e5bf2c0f15e0b6f909ba5f4996480c02832decd958c259b52c0ab26f435bff0bef0e424810e8d58e4bed8cded2632c005b01147b1ec7aabd1e48110680f374c1b871638f2c08865154f268cb8cf0179602dfa46ea5365a550b2b4b033b6fe8f5a60de0914e920152787d3f5d6a70b3f026f82105d19ec2c03239201ab47297e6037d4a7a324092711c0856d92b4e7864805ca0e3dd563b590a3b49006d498845a094be9198a036860309634f477e313cb026a8ff76c3c40128fba9205d746053be9d213c8ef24039d2fb5ad54a676fa8e48069a5e92f3767abb3f2c901bf2524d6282fd4fcfee58156b26121599b79453a49012ad204911ad2da2a259203fed1779d3019340c034b01fc84db4ed407154c8392075fa39ba632bc4efafc7038bb5dce83aa8398a9e381225550d9f945531e124901d862cb00f29c3b0362380af6d39b64a4d08c87dc9003441d366806750aa26380585c9c21153f904adb1c01c7819c13e08e9d3b58e01f1c43967c9f77277dc700376ee404a4bc2e71c6380245755e66405f76a0d1c0b05fbb55da1f85c9958e0265aa50d5717de61f4c700c96e5e521f4d4d8238a0283035de8d230f09e973a2e38111b3c886b8b2d964f8c901f06eb0f3979b75b812bc9af19098999b340c9005318a690d769c1c4723801a43dda7f634e166e31c09c710edb6c4a3bc601e4802808b8704a6e28309c501ce9e3565f92eeb3e58a051c86c0e6c3f0d62104702e1092450ba01a978c6380d616099d582352ac5c49006cc61780add4293e5e380c70ca416690b819aa1c90264f5110750f264d0079203a7db3337a0227c57b32402beb0b671fb810ebe48e03002fa01ae00ad1cf71240e748dabbd189d1da5e8e0488f6739b66eaaeb66f2408009980020800ad8001e9fe4c5f58d16f93b454e68024469629a304fc4090c9009805dc5d64487d4213e580a858bf2b348728cdcb72c0b851188c8b3d8fcac699600fc068eb17819b809cc7015783ffdef5b05f65d6b9a04001cee6e29d55a094b3340765c15e83443793de0e481bcd029b5aedd73443c500cfaff994c0c2aeb9579204bcf6b7a2db5dbc94d5cb00ec939aec85ab62388638083caf041959b20b3fab2c0699ea177db32f34aab79601ec0c2a09800dff98b724077b547d20a5c10c1ac59603b4336d3dbb61336cff240efb0029454c4603b4564817a3cfa5e5c7116cae31c043606ef634f8ea444be481f2924b83458f8248c31c0ca5e36975552f30b77648059ac2533157f49b2b0c0c3ce83f9ed57d34d1b8e016e5797731e59e685dc700c93a62b25fa00149f1920664db84b70225fded1c701b71c09b1a44677dd7e38175d50030aa5f11eacc501d90e8d2b46bda21ed8a01345251efa15f1bf0f7240f9c063209be7e2a77e052a68a38158906be94c70192e0dd01bf0607512e3802fab6be3a1cf7a6e9c501023c79c2b265d37a663804008801980ec4f315c500c1d21ae34cb39c3eb8a0322e8dce7aec98a85f7240bd53451b580b4edd76280dc93cde3d98123938f1c00a9d8684e4a079bd9b8e05188098fd38afc605c3016c9da881aaa4705c2e380b91fbeb0d5a655a1471c0800b380068800178001380002800008000380001 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                          exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 7728530796) (instOfNatNat (nat_lit 7728530796))) (@OfNat.ofNat Nat (nat_lit 7729786264) (instOfNatNat (nat_lit 7729786264))) (@OfNat.ofNat Nat (nat_lit 122065404430205956598110908887742618966016127768170896297070884108353011043577053717877015029794971284130038069495662291417515395501173158283679037770412342907441972232981360431193176836921921621401472077039191819934870464848004532291686155435626382639171696656296429813075701883176577855203114206081135425223455704345710605375282295451909402459476275219309934994589263018058264578669246135552871599111710138396872075368432543776174735375638651764644078799000925177259350171846510719098828712750353721930278220479686899240332917818388962420376409698475934123607341645467465562279507941881326980730884568072349972797734430992232667982754199288074190677676611105289561011451086159924162224815848862225239385230264711970429242780374868446865769066574652046689232971906894064319991424367154815800901343568584495932068106562098303503740241453745777899794390685717330422978521628782044501727924494266220109090944977972494890711511905960423689579824328494106804540478515815047052494057619177321516359239927221401151441668360978815873806133099739709370532303244946960158821389094564628489034073024609476189263827859038902246289361056061262128298303015823528889993085265794039716756320199558503978810284585896176900894885252416417897284598126224049655106031351558589937395711927345486202147833129648511175664589637449086823368666742955313436710660393599785655528051236278072858643054659070120287376754407406075518256562581659768099024864809415859179755855201617494313024257960573348742493917187084235239889449636086296303341891179919797440943695450058722855868254095579699644455217081711860148156055467900066350536751672439472386346249463802947198965742891335097010646757928537882313536543278290774071941000205514555998165568994161144167111915021450920921795304221824953506489722482049146643054860147473257040153149221402122991352008131210454998993645851139292459212192695610806919208100531975087542174977764571737581261972608757697582706905139478260652249811805739868038926927260589011702954951633411327267542186630874239943238034874736270702211600871292126461934410810342313828864252267891274506765269862962132618440018821491183407667386621193901743144425090605694074681946920975736862832618490881299841616765994879100317659306053447680061789183811712686965625607057738893301209153240728520651997577771078016161567600411040055155750770564971441867368979066666317488585682624697596189038798591343033098807515021203710118423629667371127684686373588318480101754612956901058480292082697066969337192679981109148732988038999846187129632214537900474284273540339144990503639011014859151531382380053798069755101136329781684607468294835864429036609480721740524324887529775633974680310483413717804987035573344271108804249180746447702503001269646161979561840764318281705882207764167212875343620498371076114389669391205284026106672277514744040418512718954580385203925575234283381543579216719308912937629761015926870418356706402799376215688733066160935820068306591929919078520425428754932810705604083198988707944485953732961701990177398260925806250266416445915527649520042861229392759849216264159982138647991751278702047907950504417903465860935288671279208516765480236445856936124242989007621937786444766968029973610068352356501489691303090379900314134546118415482881) (instOfNatNat (nat_lit 122065404430205956598110908887742618966016127768170896297070884108353011043577053717877015029794971284130038069495662291417515395501173158283679037770412342907441972232981360431193176836921921621401472077039191819934870464848004532291686155435626382639171696656296429813075701883176577855203114206081135425223455704345710605375282295451909402459476275219309934994589263018058264578669246135552871599111710138396872075368432543776174735375638651764644078799000925177259350171846510719098828712750353721930278220479686899240332917818388962420376409698475934123607341645467465562279507941881326980730884568072349972797734430992232667982754199288074190677676611105289561011451086159924162224815848862225239385230264711970429242780374868446865769066574652046689232971906894064319991424367154815800901343568584495932068106562098303503740241453745777899794390685717330422978521628782044501727924494266220109090944977972494890711511905960423689579824328494106804540478515815047052494057619177321516359239927221401151441668360978815873806133099739709370532303244946960158821389094564628489034073024609476189263827859038902246289361056061262128298303015823528889993085265794039716756320199558503978810284585896176900894885252416417897284598126224049655106031351558589937395711927345486202147833129648511175664589637449086823368666742955313436710660393599785655528051236278072858643054659070120287376754407406075518256562581659768099024864809415859179755855201617494313024257960573348742493917187084235239889449636086296303341891179919797440943695450058722855868254095579699644455217081711860148156055467900066350536751672439472386346249463802947198965742891335097010646757928537882313536543278290774071941000205514555998165568994161144167111915021450920921795304221824953506489722482049146643054860147473257040153149221402122991352008131210454998993645851139292459212192695610806919208100531975087542174977764571737581261972608757697582706905139478260652249811805739868038926927260589011702954951633411327267542186630874239943238034874736270702211600871292126461934410810342313828864252267891274506765269862962132618440018821491183407667386621193901743144425090605694074681946920975736862832618490881299841616765994879100317659306053447680061789183811712686965625607057738893301209153240728520651997577771078016161567600411040055155750770564971441867368979066666317488585682624697596189038798591343033098807515021203710118423629667371127684686373588318480101754612956901058480292082697066969337192679981109148732988038999846187129632214537900474284273540339144990503639011014859151531382380053798069755101136329781684607468294835864429036609480721740524324887529775633974680310483413717804987035573344271108804249180746447702503001269646161979561840764318281705882207764167212875343620498371076114389669391205284026106672277514744040418512718954580385203925575234283381543579216719308912937629761015926870418356706402799376215688733066160935820068306591929919078520425428754932810705604083198988707944485953732961701990177398260925806250266416445915527649520042861229392759849216264159982138647991751278702047907950504417903465860935288671279208516765480236445856936124242989007621937786444766968029973610068352356501489691303090379900314134546118415482881)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece306_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece306_q852_oai
