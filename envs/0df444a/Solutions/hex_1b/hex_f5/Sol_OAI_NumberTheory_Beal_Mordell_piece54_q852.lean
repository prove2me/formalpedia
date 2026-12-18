-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece54_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:44:02.742246+00:00
-- url     : https://prove2.me/submissions/ca8dd44d-ec3a-4666-bc18-b624abef83c8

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
private theorem piece54_q852_oai : Chunk 300603996 300610152 :=
  certify 0x70206040c08180f3020603333b4c000439a1ecb7e019da600021cd0f65bf030206039c08180c6cfe4ce40f7e509b558a00f15751e4b47c02bb030206e09ec267048232e30206b54a2834d6aab8cc205c8003c612a30638157f6c100bfc7cb69c10302031a3780d6114a2d3ec081e5c88101fb72bb7c0807cb2004d97eaad1afbc9891b04f5b53de4804d2000b2d772d5f8fc0c08194ace18500969edbdc08062b94023029b3c08062b94023029ad4f0000000100d91a6f2e6819e0000001abe9b011c502880000154b002d7206040400000647b1c5871810300000feead518e04010001adaed2505f621bbb90d27284be49005e11a9a242771031d8a06f082364d9f22596f40c08129b927536e256cbbc080a566a641853accf02069020d19e4ea2cc080f3cbff74a0954180a0c05060283014181c84a0e040505c7212838101415e65763e6e59c026c75c5024cf7e8eec5bf02dd81836c6f4d98e9206329e360d69b331201a46acb8c9f6767d781030aa3f908898789079f679608807995b75dbc03ce2104b14e3d877d41d357518100eb8ac6ecd5aed96f930dbc997142af5c56b29753957e8d8b6d8b8db260401b784b4d15d45ff4b08ae863b95ed91e20df14e02cb8cdc38100f9642536515002ae258000a73d57131c09e848014f7bf05a81d63f0085009a6b7b7cff392d0014ad07d6378a50b360405050f80998f6376de7976301b014b540755721b2d4f940198b6a913f26040bd091568c5267a798a9c1e32fb9ee9947e406b70a26d6040e1a80287eb4d5e7813d1ad287b9f28f14067b077efc1b66735e081f87f69bd951afa625a18dd431bdb142eeb3ca53ebc5eb5e040442889b20eaa00d75ee7789b91228920191714a5e3bda476af85741889d3e040c9a6b9598030d86b856070e7c39eb83ec4c83c7f22c72c223406fe04052ad1c46e6145da0c0d06068303413d89000001bb195558597020682e341303780000427c6aaa064c081a0affe8993643ae51cc1c6281d51d99edce3a7853d0337f91512395752e521a5693216c2b4bd62cb0b2617fa70206038f1b73da787f51e7cb98c08106e5cb842e2cbae3c08180c30206040c345d6c8d829609fd5106836c564ee80457354812c68c08180ef25d16c3005a5bf6a7ee539d99e82c850f8d12f8f0206032c0818103640d8f1b63ddabcbecd396b607020603dd20793ec856d5f6fe6249d81c08180d30206040c081a3f97e3c00ea90d73017390488f9000c823a52c6736040c06d81030206040eb355f795cd19dffd95ae843ff23ef11e0d73578be0a702060388001b7ffe180003800018000480002800017ffff (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                            exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 300603996) (instOfNatNat (nat_lit 300603996))) (@OfNat.ofNat Nat (nat_lit 300610152) (instOfNatNat (nat_lit 300610152))) (@OfNat.ofNat Nat (nat_lit 132737917631176513439655698767111843505806668168382632279062204782054061368408098793810393857760208323338125307073198626308739233759569619573631164236387985247495748599140904298867977463542719971053165291285968065904579607287921152637380096539262472238001184204957520642259556755559645432551903486960272214507300422117527810177722155263383819226555422595985938231433824701208535673931575162364911568962483884009762224069059077866370029374725759953201501838820958270664026393087021074185063137130692596541944040305499802088554778199195896040621595228530398264560221684344976880245685199001977631106957289917704404506418078855382790268560002610527932502373929373670356997052597620138663867984357295695149980047701585358664126026720700430257257155232197993951418239171508690885260154262973787804593013995021240527494247928268393569576598019085081772083604728110193160242294769547671812618701034451484662873086508241420821057112365568923798757627506417355419894083254217611393268011499748558665194256021213558416558940949445906178105819698165465748606390507871375102847449120041018464553565699136754689876312304860744482294340843301230740077340021245358865691236412437619076892566087042212993992240338270864325792896428612639584928649076944311760408773586814459470730827359485859789987780523506528949087637315919696772555872586283245999856539838337050155949172197803138309333077866881764399958673569787664483401731607072217049846155335009601909812300117416064691786241101880298503225366275117024321344386225926825361639034116835520175819470399162227024463190294883711242019783710687078425051021747743361837295825766013096092773191822257856605933363523498433338234008432309100844904927823169016937096778393647915844555281098743837357888004822786466422100657165368882799751441550233945271794153327240698556153435365329487322172424013810735647777063569574503348402848650726099026976272675476798721661261394398178068158377831610701092035992422532633363176233793078058916509666226463759343508278705532943480435166178661500112418460477139375976516724258400641705465207855387382765784148000040919238619216921881438006422965355322104815496604995370231571780709039472579449213644193680207196090736843378799645814140719097097485648194342121048066399182546167410605673109634659961618004118141391948287444757524709375999) (instOfNatNat (nat_lit 132737917631176513439655698767111843505806668168382632279062204782054061368408098793810393857760208323338125307073198626308739233759569619573631164236387985247495748599140904298867977463542719971053165291285968065904579607287921152637380096539262472238001184204957520642259556755559645432551903486960272214507300422117527810177722155263383819226555422595985938231433824701208535673931575162364911568962483884009762224069059077866370029374725759953201501838820958270664026393087021074185063137130692596541944040305499802088554778199195896040621595228530398264560221684344976880245685199001977631106957289917704404506418078855382790268560002610527932502373929373670356997052597620138663867984357295695149980047701585358664126026720700430257257155232197993951418239171508690885260154262973787804593013995021240527494247928268393569576598019085081772083604728110193160242294769547671812618701034451484662873086508241420821057112365568923798757627506417355419894083254217611393268011499748558665194256021213558416558940949445906178105819698165465748606390507871375102847449120041018464553565699136754689876312304860744482294340843301230740077340021245358865691236412437619076892566087042212993992240338270864325792896428612639584928649076944311760408773586814459470730827359485859789987780523506528949087637315919696772555872586283245999856539838337050155949172197803138309333077866881764399958673569787664483401731607072217049846155335009601909812300117416064691786241101880298503225366275117024321344386225926825361639034116835520175819470399162227024463190294883711242019783710687078425051021747743361837295825766013096092773191822257856605933363523498433338234008432309100844904927823169016937096778393647915844555281098743837357888004822786466422100657165368882799751441550233945271794153327240698556153435365329487322172424013810735647777063569574503348402848650726099026976272675476798721661261394398178068158377831610701092035992422532633363176233793078058916509666226463759343508278705532943480435166178661500112418460477139375976516724258400641705465207855387382765784148000040919238619216921881438006422965355322104815496604995370231571780709039472579449213644193680207196090736843378799645814140719097097485648194342121048066399182546167410605673109634659961618004118141391948287444757524709375999)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece54_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece54_q852_oai
