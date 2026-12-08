-- Prove2me | Definitions.hex_d2.hex_54.Def_DecCosetMoE_CompMoE
-- name    : DecCosetMoE_CompMoE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:49.639603+00:00
-- url     : https://prove2.me/theorems/d2541da8-a78e-5544-8fbf-f6f11c7052f3
-- title:
--   Computational Decisional-Coset-MOE with simulatable auxiliary information (Definitions 39–40)
-- statement:
--   Membership programs $P_{S+z}$ come from a membership builder: a deterministic polynomial-time construction of circuits computing $[x\in S+z]$ on $\mathbb F_2^N$ with size depending only on $N$. An auxiliary-information generator (Definition 39) is given by the distributions of $pp\leftarrow\mathrm{Aux.Setup}(1^\lambda)$ and $(z_{1,B},z_{2,B},z_{1,C},z_{2,C})\leftarrow\mathrm{Aux.Gen}(pp,A,u,v)$; it satisfies Definition 39 when both are QPT and some (possibly inefficient) simulator makes $(pp,z_{1,B},z_{1,C})$ statistically close (negligible distance, uniformly in $A,u,v$) to $(pp,\mathrm{Sim}(pp))$. The experiment of Definition 40, $V=\mathbb F_2^{4n}$: uniform $2n$-dimensional $A$, uniform $s,t$, $M_0\leftarrow\mathrm{iO}(P_{A+s})$, $M_1\leftarrow\mathrm{iO}(P_{A^\perp+t})$, $u,v$, auxiliary information; $A$ gets $(|A_{s,t}\rangle,M_0,M_1,pp,z_{1,B},z_{1,C})$; after the split $B$ gets $(u,v,z_{2,B})$, $C$ gets $(u,v,z_{2,C})$; win iff $b_B=b_C=\langle u,t\rangle+\langle v,s\rangle$. Also the empty auxiliary information.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, §8 p. 72, Definitions 39–40 pp. 72–73

import Mathlib
import Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # The computational Decisional-Coset-MOE game with simulatable auxiliary information

arXiv:2608.18841v2, §8 (p. 72), Definitions 39–40 (pp. 72–73), Corollary 4 (p. 76).

`P_{S+z}` is "the canonical circuit that, on input `x ∈ V`, outputs `1` iff `x ∈ S + z`", and
"all circuits compared using iO below are padded to the same size" (p. 72). The canonical padded
circuits are given by a *membership builder*: any deterministic polynomial-time map
`(S, z) ↦ P_{S+z}` with this functionality whose size depends only on the dimension `N` (the pad). -/

variable {G : GateSet}

/-- A membership builder: `mem N S z` is a circuit for `x ↦ [x ∈ S + z]` on `𝔽₂^N`. -/
abbrev MemBuilder := (N : ℕ) → Finset (F2V N) → F2V N → BCirc

open Classical in
/-- The builder computes membership programs of uniform size `sz N` (the pad), from the
canonical descriptions `(1^N, ⟨S⟩, z)` in deterministic polynomial time. -/
def MemBuilder.Valid (mem : MemBuilder) (sz : ℕ → ℕ) : Prop :=
  (∀ N (S : Finset (F2V N)) (z : F2V N), (mem N S z).WF ∧ (mem N S z).nIn = N ∧
      (mem N S z).size = sz N ∧ ∀ x : F2V N, (mem N S z).eval (f2Str x) = [decide (x - z ∈ S)]) ∧
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ N (S : Finset (F2V N)) (z : F2V N), IsSubspaceF S →
      g (tup [unary N, subDesc S, f2Str z]) = (mem N S z).enc

/-- **An auxiliary-information generator** `Aux = (Aux.Setup, Aux.Gen)` (Definition 39, p. 72),
by its output distributions: `setup λ` is the distribution of `pp ← Aux.Setup(1^λ)`, and
`gen λ pp ⟨A⟩ u v` that of `(z_{1,B}, z_{2,B}, z_{1,C}, z_{2,C}) ← Aux.Gen(pp, A, u, v)` (a tuple of
four strings, arbitrarily correlated). -/
structure AuxGen where
  /-- `Aux.Setup(1^λ)`. -/
  setup : ℕ → FDist
  /-- `Aux.Gen(pp, A, u, v)`, on the canonical descriptions of `A, u, v`. -/
  gen : ℕ → Str → Str → Str → Str → FDist

/-- Both algorithms are QPT: uniform QPT algorithms have exactly these output distributions. -/
def AuxGen.IsQPT (G : GateSet) (Aux : AuxGen) : Prop :=
  ∃ SetupA GenA : QAlg G, (∀ lam, SetupA.outDist noO (unary lam) = Aux.setup lam) ∧
    ∀ lam pp a u v, GenA.outDist noO (tup [unary lam, pp, a, u, v]) = Aux.gen lam pp a u v

/-- Statistical distance `(1/2) Σ_s |d₁(s) − d₂(s)|` of two finitely supported distributions. -/
def sdist (d₁ d₂ : FDist) : ℝ := (1 / 2) * ∑ s ∈ d₁.support ∪ d₂.support, |d₁ s - d₂ s|

/-- The distribution of `(pp, z_{1,B}, z_{1,C})`: `pp ← Aux.Setup(1^λ)`, then `Aux.Gen(pp, A, u, v)`. -/
def AuxGen.preReal (Aux : AuxGen) (lam : ℕ) (a u v : Str) : FDist :=
  (Aux.setup lam).sum fun pp p => (Aux.gen lam pp a u v).sum fun z q =>
    Finsupp.single (tup [pp, comp z 0, comp z 2]) (p * q)

/-- The distribution of `(pp, z̃_{1,B}, z̃_{1,C})`: `pp ← Aux.Setup(1^λ)`, then `Sim(pp)` (a pair). -/
def AuxGen.preSim (Aux : AuxGen) (Sim : ℕ → Str → FDist) (lam : ℕ) : FDist :=
  (Aux.setup lam).sum fun pp p => (Sim lam pp).sum fun w q =>
    Finsupp.single (tup [pp, comp w 0, comp w 1]) (p * q)

/-- **Simulatable pre-split auxiliary information** (Definition 39, eq. (95), p. 73) for
`V = 𝔽₂^{4n}`: there is a possibly inefficient algorithm `Aux.Sim` (an arbitrary probability
distribution on pairs for each `pp`) such that for every `2n`-dimensional `A ≤ V`, `u ∈ A ∖ {0}`,
`v ∈ A^⊥ ∖ {0}`, the real and simulated distributions of the public parameter and the pre-split
strings are statistically close (`≈_s`: distance at most a negligible function of `λ`, uniformly
in `A, u, v`). -/
def AuxGen.Simulatable (Aux : AuxGen) (n : ℕ → ℕ) : Prop :=
  ∃ Sim : ℕ → Str → FDist, (∀ lam pp, (Sim lam pp).IsProb) ∧
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, ∀ A ∈ subspacesDim (4 * n lam) (2 * n lam),
      ∀ u ∈ A.erase 0, ∀ v ∈ (perpF A).erase 0,
        sdist (Aux.preReal lam (subDesc A) (f2Str u) (f2Str v)) (Aux.preSim Sim lam) ≤ μ lam

/-- **An auxiliary-information generator satisfying Definition 39**: QPT, outputs probability
distributions, and simulatable. -/
def AuxGen.Def39 (G : GateSet) (Aux : AuxGen) (n : ℕ → ℕ) : Prop :=
  Aux.IsQPT G ∧ (∀ lam, (Aux.setup lam).IsProb) ∧ (∀ lam pp a u v, (Aux.gen lam pp a u v).IsProb) ∧
    Aux.Simulatable n

/-- The empty auxiliary information `pp = z_{1,B} = z_{2,B} = z_{1,C} = z_{2,C} = ⊥` (Corollary 4). -/
def AuxGen.none : AuxGen where
  setup _ := Finsupp.single [] 1
  gen _ _ _ _ _ := Finsupp.single (tup [[], [], [], []]) 1

/-- **`Pr[Comp-Decisional-Coset-MOE_{A_moe, Aux}(1^λ) = 1]`** (Definition 40, steps 1–7, p. 73),
`V = 𝔽₂^{4n}`: uniform `2n`-dimensional `A ≤ V`, uniform `s, t ∈ V`, `|A_{s,t}⟩`,
`M_0 ← iO(P_{A+s})`, `M_1 ← iO(P_{A^⊥+t})`, `u ← A ∖ {0}`, `v ← A^⊥ ∖ {0}`, `pp ← Aux.Setup(1^λ)`,
`(z_{1,B}, z_{2,B}, z_{1,C}, z_{2,C}) ← Aux.Gen(pp, A, u, v)`; `A` gets
`(|A_{s,t}⟩, M_0, M_1, pp, z_{1,B}, z_{1,C})`; after the split `B` gets `(u, v, z_{2,B})` and `C`
gets `(u, v, z_{2,C})`; win iff `b_B = b_C = ⟨u, t⟩ + ⟨v, s⟩`. The programs `P_{S+z}` are
`mem (4n) S z`. -/
def compMoEWin (O : Obfuscator) (mem : MemBuilder) (n : ℕ → ℕ) (Aux : AuxGen) (A B C : QAlg G)
    (lam : ℕ) : ℝ :=
  avg (subspacesDim (4 * n lam) (2 * n lam)) fun S => avg Finset.univ fun s =>
    avg Finset.univ fun t => avg (S.erase 0) fun u => avg ((perpF S).erase 0) fun v =>
      (obfDist O lam (mem (4 * n lam) S s)).exp fun M0 =>
        (obfDist O lam (mem (4 * n lam) (perpF S) t)).exp fun M1 =>
          (Aux.setup lam).exp fun pp =>
            (Aux.gen lam pp (subDesc S) (f2Str u) (f2Str v)).exp fun z =>
              A.runSplit noO (tup [unary lam, M0, M1, pp, comp z 0, comp z 2])
                ⟨4 * n lam, ofF2Mat (cosetState S s t)⟩ fun y σ =>
                  jointAcc σ
                    (fun k => B.povm noO (tup [unary lam, y, f2Str u, f2Str v, comp z 1]) k
                      (· = bstr (decide (ip u t + ip v s = 1))))
                    (fun k => C.povm noO (tup [unary lam, y, f2Str u, f2Str v, comp z 3]) k
                      (· = bstr (decide (ip u t + ip v s = 1))))

end DecCosetMoE


