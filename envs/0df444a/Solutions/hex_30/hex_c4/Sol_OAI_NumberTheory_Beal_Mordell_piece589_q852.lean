-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece589_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:45:51.962433+00:00
-- url     : https://prove2.me/submissions/9f0e8582-6601-460a-94a4-a7fb80b4f169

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
private theorem piece589_q852_oai : Chunk 30221275212 30238077013 :=
  certify 0x30001b000066bc32c80b4b39ab9005da963b467371bb598a056dca451c22b76278cf240311c669c62265d786864814b14c91d289f1adc0432bc97a2080e057b860197497cd664a15a0f040eb9dce48dde3651ad6f9606d18c76eb727ea3e3f03de2eb39b1c86a1c37792022b384b11cca0bc96c30003265d89638bb3dd8048a8fbcab8599c29011c0b58e36e70465456da9e4807b8015ed815924a1f3c90070ef5e14cd3e02b7da3807d76f513b3224171694900ded1f18a0d78c5dd810006300005000650000448673421400423b189b2c033e72a389eea9def18e9606a524d4e438ee7c5a2c703161194f92adf781cfa9201a628e8d467c48865ac700c6465aab691a48b3d6380402f34a445e4b8a6b0c0d8e5e76762f3996ee62818feceae8236648b9c102a8bf8f272f66dd0b8201857dd06512e5c43580cb005a3b668744f1525d80e343206b3823e8766cc901b6b5474ea132a55d8018305a87079b989fb71c0c250e000b067745c81deaef5a26bd4ef7efc03b30fbfda4692697e54c25ec805a249cd6ce1b5738f8c433c1f0a0c0055b0a8678039e212f0b4253d06fc039a4398e3a81b4ce3b73d1ae011c71dc4daa915b6ef0903469e600cc76292e581b6f5992b9661f676fc02c77390dfca12d87118e3fae039ad0ad0d9231b2fa000ca0000a000ca00005c088cfd3f8b8a67134a58079376944184156cbb0c00c3b8a7581b49003958e013fd9ca24a8e4da53f54b03aed189e2e6da5c6538a0017043741637ce04bf0017acba525832cadff2380712240040acab1c5db1c093faf6762cbc674378600a757f008a7da2d83b140d7960a31c43a78b27e067e776510c81150cdc3002aa2ace254e7deadf803b8c7213185389be70c0d068deee83789e412080023d3bb020762fda67ecd00f11bd88dc0b5a00cacc6d07ea9969cdc44b01d1aadd5f400c9759f803210467b8bd808487dc9008976b502f0a4a9ca2d92057a4296df398fae4f40694c651b4441785ce86480a0c018a2973745bb645e4f8e01b8625b1c0a94c1f69c700651c9a25342dd3043676faa0305cea23cb9be52e3e0a849866ee945afdb86013e0f4cf75d4b34486edf5540004ca82455ba83dc7cd05ebebb10e1146c5f1c02c0ead1116e42ab5e8020b7d6b56c2d34eabbc9f4c0cb37fbc0de6b44dc7a2057a316d1a91b1973ecd00691f9e39009b85c4618180c78e96a021660a070cd004fa11f6e37ed36a0088d8dcc3d09ee7c56550d3020ae21103fc0961d2f59a206cd3de8749cc70180295f6fd2a248c7a045faa1618e2bfd7c2f1402dee55d075eafa25e81bc3cce1020b30411e91c0755f02df9628555c8016295b4e7b40221d14eb5103462cc528b567596be7305f58242f775bc100585d22259306657e094873b20621094e092ea91ee3e80032800018003280001981814d01f7d32e238b9601ec8bee1c007ef59cdc703a145d43ad6f5830ee18057ab10ac87892c55c10016f642e0828ea760d16581a6f42c118384ec9afc080031800148000a8000180002800008000980007 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                        exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 30221275212) (instOfNatNat (nat_lit 30221275212))) (@OfNat.ofNat Nat (nat_lit 30238077013) (instOfNatNat (nat_lit 30238077013))) (@OfNat.ofNat Nat (nat_lit 978422918867366604071434593713240107849204297625117264841923223920320823421794226750940471951616763338685558750832599104781220675805661482577447261966642567131480162412424686123710067582522822492223676272211245733713767972065740469620648139537754392949203802524278459519210934644086428568645479845287725668585470339288859313010498537055414201019788876214880118047226231558896894173965566256513912223938030752158901853632655077913525786861298156695487274781920621718033744608022270365286640261606536281366040572612172986160919599450204976551218302286071657639908020965239276019958980541999931767005895946161340008136715317177640610687398354767756756828405778784600970735169842695485671132135330553805056465981325544862329037839517158550844284316543167680878156982910529739293920942770320586386672877824861551551756986277532591203266051646688897004900504868573913226863036303224728934567132759333929412235257057375214200086075556013033375174627471441584026860420023174430414292853344696334730458277326650353716314414279088032094604845708594129615960747286062107554997507687183534498074979261474422209132729970737114387403391328629949093770769153841067191547905878833257798599811749730586447543280426799283753101321529775989290246533827542284403210748634585106171296560324655313583740875473933272002572637357776566928555327197381402152439607124153209379212148112342082655921911890109538251879630353599011563810397003443507676120789647344443420840580334336680264350103384669936574201815832813856378107011295917854605609144143468037026742759631369682877763238157426759538212724048088971231655145567154177680413199530483711958838956729241821875338596637524818179040694139057883480529766594055845579696824823185499119187407265192220640638376173978669906138842794992563183717477909927465698962000263228420225696639204429239682735051661595178178987930601678696078868119431962628707679803583054274182395337317907750178358906951797361476202097159741526899354954869058365015430445663748273461589981966372030129254150132433700734388538343935159897341078632074610986626048467053215260318696804762507474438325710402278922095512823461504602005672613924660977709510932683618481830925725782712680849271245494094364858743536570062888729719937447793468825017772308023428323122465382604717908091495102033840792797737891987853163758134766475442462318742025537772839677269834686075918729599509644434903441757980172153186492660420282224667335192061707245922870137412665289777588050220892999661453283793163450721243296056202246343581017489403665599366602498646375467197018171082601535135333395123726351639665479044473755862857198189050791653159847890229039930330217329339822979553680687111) (instOfNatNat (nat_lit 978422918867366604071434593713240107849204297625117264841923223920320823421794226750940471951616763338685558750832599104781220675805661482577447261966642567131480162412424686123710067582522822492223676272211245733713767972065740469620648139537754392949203802524278459519210934644086428568645479845287725668585470339288859313010498537055414201019788876214880118047226231558896894173965566256513912223938030752158901853632655077913525786861298156695487274781920621718033744608022270365286640261606536281366040572612172986160919599450204976551218302286071657639908020965239276019958980541999931767005895946161340008136715317177640610687398354767756756828405778784600970735169842695485671132135330553805056465981325544862329037839517158550844284316543167680878156982910529739293920942770320586386672877824861551551756986277532591203266051646688897004900504868573913226863036303224728934567132759333929412235257057375214200086075556013033375174627471441584026860420023174430414292853344696334730458277326650353716314414279088032094604845708594129615960747286062107554997507687183534498074979261474422209132729970737114387403391328629949093770769153841067191547905878833257798599811749730586447543280426799283753101321529775989290246533827542284403210748634585106171296560324655313583740875473933272002572637357776566928555327197381402152439607124153209379212148112342082655921911890109538251879630353599011563810397003443507676120789647344443420840580334336680264350103384669936574201815832813856378107011295917854605609144143468037026742759631369682877763238157426759538212724048088971231655145567154177680413199530483711958838956729241821875338596637524818179040694139057883480529766594055845579696824823185499119187407265192220640638376173978669906138842794992563183717477909927465698962000263228420225696639204429239682735051661595178178987930601678696078868119431962628707679803583054274182395337317907750178358906951797361476202097159741526899354954869058365015430445663748273461589981966372030129254150132433700734388538343935159897341078632074610986626048467053215260318696804762507474438325710402278922095512823461504602005672613924660977709510932683618481830925725782712680849271245494094364858743536570062888729719937447793468825017772308023428323122465382604717908091495102033840792797737891987853163758134766475442462318742025537772839677269834686075918729599509644434903441757980172153186492660420282224667335192061707245922870137412665289777588050220892999661453283793163450721243296056202246343581017489403665599366602498646375467197018171082601535135333395123726351639665479044473755862857198189050791653159847890229039930330217329339822979553680687111)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece589_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece589_q852_oai
