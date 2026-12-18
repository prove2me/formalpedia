-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece744_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:51:14.168222+00:00
-- url     : https://prove2.me/submissions/d3b9fabb-919b-42da-b564-dbe55e39d46e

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
private theorem piece744_q852_oai : Chunk 46694980628 46738071576 :=
  certify 0x1cccaedcb895995b94e2818787df7001afc7c0f0c01c36ccbd7063fc2760280904a93e2075afb040800238001980037800165548b74d2c8c879b4324809f80f764e5a56b5f4b72c00b14e20ed9c051333ba4805f5bf87562aaef5b9af2c003b5eb3d00c3159f98603cc6cb3c6410381ecbc700c5798e42ce39415d807b9c6474101d4e904b1c0c21e7db391307f97603a5e494648052b975b1400523a08aeed4d4c860806aa9bc6a3b78deb9c102b2dc1a15e13ed3b7a019c64e5a65cde93bc7c7000261a2cadda8aadd8060791daf7712e9c2834901a14df162307a59b80de6d1f719185a7a34f1c02004a648ef7bae55e8009fbe0ee0731fef21c500a93718bc36af0ba8e180545f1ab9d08efded3a109b5c0f3c53681185625a7b0006900029000650002241f7e25d11b20c17fcacd009078e21d5386e512ba380d56b3216cd714553c3c9031ce16a5504a8fa2d56380236a05b64de1941b9ec90123e206f51174ee4f820726d802c704f84ed9b1406060176fe9c63980702cb2c70053091acd9be0620142b9f4a93aab00c30404b398a58c90ec79a60807530c7bee5c276d77272c02cc1d906857fd660698e4893ec57aaea7cb240d8e75e001089bbdc8068285894e293e1b3f472c07817bca555aab35c801c6a73363a2b266797c903866fb51c0c021dd8e18035500760912a5596fb26ad5014b897b39b1119db7e3640bdf5042d29a3c102000be0003a000b20002d5a30ca324460725cd8a0372818c9872f538c6634b0093eb80598f00c69f82030d2d9e568c5b3a303140228489ef07e2c6b8b86047c886e2e43de1879dc70074c67d9a37095bad98a032a93f452f23500e30404f17ce3267b9accc78600497b28927456de2b040c7c8aee14602a3ca6080c0c034f86360e0b8ab21b2e4806bdc961330fbea39004cbbb8e07a7d2d17a0221104f49f3fa33c6c300b5e27144f371eb5d810c067ce2c690258ac10069717431ccae8fa335498eb80394404b3e6b12b4f4547c8ea4d41648e1618078af22ee5bc79a0dae7899d9006ee2690b921d15b7f00055000130004f0000dfb868a289a2bd2f1cb1c03e816c9e8542d2d424648051b4c80408841bc930c057808a10b483c6182e2806b9d88ef65d99e86271c03578913ce3ee5ec89f8e012822f6491ef4603cc303c911cc6a5b9ade77a06ca65d2669c3cec7bf02b20a794b98d95a5d8034080b121fd301661192c0cb796e6916273845e80f8030d15e61c41de8c501273cc30cae016201e3729630635efe3f0406060389fe04a48ab2ad3d80024800038002280000e84bfd2cce323da5178e01ad903663d3ed9f6ccccb00b3f7a95280d2799399920122ef5a277e742cb56d240283446ac237b74225a2806ba03f8561bfc1b9005e2be599ce6562487a38183fe1c0385141ba8e71c0567266b6f622d776e0805685019e11d7222870c0fb7137a5eb0e435c804368ae5466337d48c102b8135acb2549c6dd802ad44aa8c39745e05c50055c7a168526ac272010cd8ef0f3ad9b0ffc300fa8ef6c5e961057204000fbffff4000ebfffdab1bc02753a7edabed32408001a8001780011800038000c8000a8000d8000b (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                         exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 46694980628) (instOfNatNat (nat_lit 46694980628))) (@OfNat.ofNat Nat (nat_lit 46738071576) (instOfNatNat (nat_lit 46738071576))) (@OfNat.ofNat Nat (nat_lit 20062536805025010876351719057950130326296617666347184584247849360714102279522701031952381434793209375551171563535076599923984898062275261402157046690829333667971206122486497281468455548377211585607335036592228269623658097900455548125760332470364039569205120408250944670184927251184171623451172917238276281088796747895876602474655191817149099767773877728684901151030314102320062905460908825299433982142002021212796750715059583215124630997894868766959574715371626862938510013764700528875893888978337649288585978648606821556801578750415579312403800904492275581591824146197064187833127860475208849974023691282069258875441208610435323407939144795476046550960985644352108167117704097198663106507873555628602605961087040507718353702813358101797856744036435978565075457356727758563323678769806734913858856427958845099123118422042435297196753880383402426581049444084334565463065740272467128898112000455197751994728368635060672622276491386102799007011836065405863052631849801762644198806586814278542165528797093696838289084622349849342011989007873845823404213872932360357447943802235988740292628582789932401438254195619701460235240359699242217586825339524010265314493478178999377624798761160694371963384412255222077019946583540437646904079613980482727387170280983443039003779308446633540448252772884068500571420116561422835031401458148532356442500233009898336844222805645013529958361654626636325514277378913493345717959874749419913965334818147561195537907011813627236351288932030687304635005080665031199905853297557833919175377787825823378009231998234414016723280638520069012989759558412407734822746303099035380802018500962264376351335672128130613155046030703094793613686339232051383073781441284110735989217900498655096659162400722234492497358608810679195946963974059582044914486975797756543356920017084477288945445755959497848853569327828664404027351473436794234351415701953967020877362547143203890347994484020706180694680953644474474744872885389550624665490141733143736743588687035433292124067567455958999756672840903432970191771837619209455217268831061187867434139395309606189911845581167610620161831913951184816405357076583134087472845292062212170620516631599694427563085567160605085772919026535480217043070065212246834959581536517688365248369058384415300023563684257115804249573444224778665591704290900325917603063196378674116565917397949128142275594349089777754473202727692914451946881999200134049303522900336812250198450943339653096361180135506917958678866607227771498572230812119143414667450128769689930153385603397006710168965187365964998379879217908230088452156532237390776350163156820226910008808617719136791425032079003672450518660109991438978167919644258387719473114106795114109934991822335119995680172945965393957359529665263871329006863343097684545297186827) (instOfNatNat (nat_lit 20062536805025010876351719057950130326296617666347184584247849360714102279522701031952381434793209375551171563535076599923984898062275261402157046690829333667971206122486497281468455548377211585607335036592228269623658097900455548125760332470364039569205120408250944670184927251184171623451172917238276281088796747895876602474655191817149099767773877728684901151030314102320062905460908825299433982142002021212796750715059583215124630997894868766959574715371626862938510013764700528875893888978337649288585978648606821556801578750415579312403800904492275581591824146197064187833127860475208849974023691282069258875441208610435323407939144795476046550960985644352108167117704097198663106507873555628602605961087040507718353702813358101797856744036435978565075457356727758563323678769806734913858856427958845099123118422042435297196753880383402426581049444084334565463065740272467128898112000455197751994728368635060672622276491386102799007011836065405863052631849801762644198806586814278542165528797093696838289084622349849342011989007873845823404213872932360357447943802235988740292628582789932401438254195619701460235240359699242217586825339524010265314493478178999377624798761160694371963384412255222077019946583540437646904079613980482727387170280983443039003779308446633540448252772884068500571420116561422835031401458148532356442500233009898336844222805645013529958361654626636325514277378913493345717959874749419913965334818147561195537907011813627236351288932030687304635005080665031199905853297557833919175377787825823378009231998234414016723280638520069012989759558412407734822746303099035380802018500962264376351335672128130613155046030703094793613686339232051383073781441284110735989217900498655096659162400722234492497358608810679195946963974059582044914486975797756543356920017084477288945445755959497848853569327828664404027351473436794234351415701953967020877362547143203890347994484020706180694680953644474474744872885389550624665490141733143736743588687035433292124067567455958999756672840903432970191771837619209455217268831061187867434139395309606189911845581167610620161831913951184816405357076583134087472845292062212170620516631599694427563085567160605085772919026535480217043070065212246834959581536517688365248369058384415300023563684257115804249573444224778665591704290900325917603063196378674116565917397949128142275594349089777754473202727692914451946881999200134049303522900336812250198450943339653096361180135506917958678866607227771498572230812119143414667450128769689930153385603397006710168965187365964998379879217908230088452156532237390776350163156820226910008808617719136791425032079003672450518660109991438978167919644258387719473114106795114109934991822335119995680172945965393957359529665263871329006863343097684545297186827)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece744_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece744_q852_oai
