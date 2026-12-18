-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Mordell.piece148_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:29:40.98825+00:00
-- url     : https://prove2.me/submissions/ed139177-568d-4b87-9210-f50783871be9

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
private theorem piece148_q852_oai : Chunk 3813146664 3813444648 :=
  certify 0x148921237227e6f2760530b47cf7c9b0033b034181a0c08257126bd94168879e8e03cf9de0dc525a3d93f02981975f66bc6820c8ab4a9c7ecea31468652931e8a6686982eb8b912a50f9529e0380b8afdebb8d32df2584f456caeb7d71c6380136d04d8d66bbadc0ac0717fa0bcf41baa32e6ce9d670e648886c1b34e65f5ce807b7f202b409378a6062cfe5ce586d7b2e2a96f19f9a0034f9ca1818f3d8bed3a88ab4ec0ac4521355feaa6abc0169f49b89ffba6847b947d46a1890b6f4feed61c137dda7810b1a4064ded9134e08925482fdcf067979a38092065fce2fa811b90271b094dade25efcee912c6bf60711926f5748e9d8219d7023863a84da9d9a18bae980dd332ecae32aecb962a7757fecec9304b3648198e481c9fba1258ec0a50d2cf91ba556de9a8e01614c355da7ba704f40a09964c0980d8d3117cee6accdc97d654d655a5292b47aa63fa754facd410a01102a880fb2e11cda121ccbb36304501d6ffcbd118607499627087fd524bb0353957fe3d37616b682039a81a83ee42a1253f02b6a5f33a531ece00e9920345a75bbae42026ef409d3127b17aa8872a30fcba73978b9d8a81c9ceda973696486dea2c034531e43f93ea81bb490d853e46acb9eb794fe8fc03eb080e8e0078201945dbe5d4e409fa4348be1b0c488c57a9ffc1b2decaa4d33aa3b1aa196b89e0f9b09168fa181b8296585bdfcccb9ccd93a7ee49e8ae3eb648180c43c3200a3542ec0aa9758bae1ddea9f5980d6afb0abeca378ef0dda6c3e85c7580a3ae9a0b1569bf36a80fb7c5f700a9edb4e723dda87bc25939f328a03236787fa3877913b027ecd3fccf6cc9b7c901a7d08e16a0abc3aa4f3b8c2a57c9ac7edfcf64267a04730f8fbf185132e02690e9cff96d20d352381ffa7ef78490916abd00c467ebe96ec34227a03abf887fffaabb8b3f0200091fffff1d91ad41b769351ab8920412be0a5d5cbf443ca6f3408dd038ab1b1286cfcfd96043439e90f33e34d3cd34b0302ee87ce435f1ff81392044f10897423c577158324066b1f09b73974032e081337d987b7aea1cdc30c066ce4bc5f4ab7129c6281848952d04ec078cbd028fc120f082597d0d618124c4f5db6f9531b5ee0cd025b67835b8e5e1c70eb66780fb7e1e31d0e22b454101d844f9d4612252732e3813eff792b07fc4b502c7ea4899fd0f3b8fbea58188cda0263b3229666249027022cee178a291bc963814d0e1d22e8d6f1daabc90074494bb2eb073ba6b8a06bba7eab68da070bb02a5837637f6de5b08e180c72078e256ae990dc4f9a356c0985aae3b67232fbde7ef5c02b346988c12bac501ed7556e5500d175c38a01fbc83595d3c3f85e41240a5ee45c77e8272943860616b51c6aa4d4f8be13cb02634682d6dc425889f8171a4cc971fbc60d2f71c0b57edd3ec9d1ef277e02ff0b529853cc54cb7d745302ddab2efc08e2069cd6cb38f1ae5856ce86924094bb916f027360c7603100e821a1f579dfb4161440658eac33914dbd1c807a3b6eb154f34301b0e483bd2de2eae975f346b8184a995352123ea38f224d9edd76547d361f80d14cb90855a41435a2f9510319647af3e78405b7394cccd717f0165dabb1c0ae67cd91fe45ca697e02e16d415fe47eff53040bb85af38e1d4f65a2e16d415fe47eff53040b7d27786a4f556d885576d4edebc16bf86cf02c587f27a672846fd9a381df9245bcfe6d2b502abb9dff53e5dab9867d73aad84db5acb961819a254edab6cb6f4659cf07e8339de1ea8151129be78904534e276f09d21fc0e09b03d29b0171e2c7d9f844edef6569acfffb98beff9f7e05832c791fe1ab2f823e7b6a9bf3ff825a8e053e27f6cd280f8bf3f028f90945901f4582dfb368ab38b1e22f0e4f00f4017855a97141969d9b3cb2b38af366b80dbf6e4e72f113b4eec90a824f871f51de3bb9b206d0810968e67b71f5a7684cf8634d09ec2d6324816b506ba2bf70bb18018b800457fff67fff3800017ffff8000280000 (by 
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 exact (by rename_i ec_h0 ec_h1 ec_h2; exact (@Eq.refl Nat (OAI.NumberTheory.Beal.Mordell.Check.fast (@OfNat.ofNat Nat (nat_lit 3813146664) (instOfNatNat (nat_lit 3813146664))) (@OfNat.ofNat Nat (nat_lit 3813444648) (instOfNatNat (nat_lit 3813444648))) (@OfNat.ofNat Nat (nat_lit 229921097569825025324984471335683750360580244140671918111425382023237640693712741556919464991522434683041773234457848075570232812874129279508790152725584450683154198711821101865291487859470850525622174331574483118160659752982813891344524227630177762545846732135412390377090988624242220944424370452897461838287449579543489012603481877948911541569510844276588716639285106798136400982126944188836981978033890782547076830418486278174296612778005098058971700962992584911075698224544625389629551671799520183775074467082327442642255358539759154219752718879147162450372713718110784513842343558684978002900653425115178335718207408837322283890600999162403252179824471675045360023905709749830259776913510642790550591754381710582995720077801941108613238010558882558980804376093750023813101019850449054316693090863464830086265245186011052140954301264184500448189687922148074433139452363477355809164379500116661721124712834989045593908957344088299503232160235750341950749991561870164944940450534771671969354226310355782161570611903297745301818792557638081442883798796712567002230648516484920879826520520548062881499495260345065097227815462874969935306580413192757332028679234057940313423607970940867504316416813228107264418870749626746545104101594555740789477412464964253547098262559105452956779255509481084315343455932905439092277563306354221980246372200154600660780724789711139592925349146452371671518406355892842470356311772153934210338824138666837343532488583566937590720230556487139631460738126095347129624581010717121355777996380110716391044253832388269825703317676257776378930517888128810142434956260313765230573944811705294869130170102122270466183591335500059341353127675945441002657261119102664265124402167920953587759907142653991878476111392765449467190381279530206607951823160289604312193865836263130219632367186755542076646831456891329863800329857736110725612729534430078452922178418302040142723114914650461035079402670515559261258679005623304943628918702494884484436662993713837441168155931850753890975851154149454342776220835643504970934046797707960087403999091896161792433586816828550276922998361538164867920361488103436084602139062623042516636600559875313832936952865791475152329574999239867966642016403373345165563650893874317628387177759801208612136298601573383347742685946224222790792481368972914336892505839947445344034193869674115055293705425063079072895443249348714305233764547090488112242821154153505874853671209435664519685467676791143863220491006417134336679836801816562670736946298124038765438649098769444804379468660755992834046845417792878838475563649531748102276760861919227222708011954898965008583242286018170986842749561173075187452895900821478800759288255885666154728402291930879450310779376479700314444010269900219111317948486025411426122712177098086038022771853582741111618656264417041068696328523857449063955266647613910921745144005581848202356151988799536986620358171738131316122191018989335107303829081849361743436805624994943923663849593562743345511553973596829100641856645148153821475356470308122017103907683237891862143437720405111795886058333814934529343540497266243576337765450352799853554415236397858384574160258491228700017289972558434246862082275491391457653046684849703687927528865794457463646760337905651751503587779251376292507922791757054088956072520150374455575140377880981021497449210676228473567991711763431694175136170136487421506250139069835684964081409451294191489082368929642504026343901992419511420329074836718317935788032) (instOfNatNat (nat_lit 229921097569825025324984471335683750360580244140671918111425382023237640693712741556919464991522434683041773234457848075570232812874129279508790152725584450683154198711821101865291487859470850525622174331574483118160659752982813891344524227630177762545846732135412390377090988624242220944424370452897461838287449579543489012603481877948911541569510844276588716639285106798136400982126944188836981978033890782547076830418486278174296612778005098058971700962992584911075698224544625389629551671799520183775074467082327442642255358539759154219752718879147162450372713718110784513842343558684978002900653425115178335718207408837322283890600999162403252179824471675045360023905709749830259776913510642790550591754381710582995720077801941108613238010558882558980804376093750023813101019850449054316693090863464830086265245186011052140954301264184500448189687922148074433139452363477355809164379500116661721124712834989045593908957344088299503232160235750341950749991561870164944940450534771671969354226310355782161570611903297745301818792557638081442883798796712567002230648516484920879826520520548062881499495260345065097227815462874969935306580413192757332028679234057940313423607970940867504316416813228107264418870749626746545104101594555740789477412464964253547098262559105452956779255509481084315343455932905439092277563306354221980246372200154600660780724789711139592925349146452371671518406355892842470356311772153934210338824138666837343532488583566937590720230556487139631460738126095347129624581010717121355777996380110716391044253832388269825703317676257776378930517888128810142434956260313765230573944811705294869130170102122270466183591335500059341353127675945441002657261119102664265124402167920953587759907142653991878476111392765449467190381279530206607951823160289604312193865836263130219632367186755542076646831456891329863800329857736110725612729534430078452922178418302040142723114914650461035079402670515559261258679005623304943628918702494884484436662993713837441168155931850753890975851154149454342776220835643504970934046797707960087403999091896161792433586816828550276922998361538164867920361488103436084602139062623042516636600559875313832936952865791475152329574999239867966642016403373345165563650893874317628387177759801208612136298601573383347742685946224222790792481368972914336892505839947445344034193869674115055293705425063079072895443249348714305233764547090488112242821154153505874853671209435664519685467676791143863220491006417134336679836801816562670736946298124038765438649098769444804379468660755992834046845417792878838475563649531748102276760861919227222708011954898965008583242286018170986842749561173075187452895900821478800759288255885666154728402291930879450310779376479700314444010269900219111317948486025411426122712177098086038022771853582741111618656264417041068696328523857449063955266647613910921745144005581848202356151988799536986620358171738131316122191018989335107303829081849361743436805624994943923663849593562743345511553973596829100641856645148153821475356470308122017103907683237891862143437720405111795886058333814934529343540497266243576337765450352799853554415236397858384574160258491228700017289972558434246862082275491391457653046684849703687927528865794457463646760337905651751503587779251376292507922791757054088956072520150374455575140377880981021497449210676228473567991711763431694175136170136487421506250139069835684964081409451294191489082368929642504026343901992419511420329074836718317935788032)))))))

end OAI.NumberTheory.Beal.Mordell
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Mordell.piece148_q852_oai := @OAI.NumberTheory.Beal.Mordell.piece148_q852_oai
