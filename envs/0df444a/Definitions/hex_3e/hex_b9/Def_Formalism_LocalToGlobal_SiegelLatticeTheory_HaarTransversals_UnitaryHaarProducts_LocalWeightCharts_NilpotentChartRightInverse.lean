-- Prove2me | Definitions.hex_3e.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilpotentChartRightInverse
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:51:25.68861+00:00
-- url     : https://prove2.me/theorems/3eb9cb0b-6ed8-5745-9a3d-146427944e36
-- title:
--   Nilpotent Chart Right Inverse
-- statement:
--   Definitions and structural lemmas for Nilpotent Chart Right Inverse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/NilpotentChartRightInverse.lean

import Definitions.hex_f3.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_DDMulApply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
namespace WlocSk.NB
variable {k r : ℕ}
def blk (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) : Ix k r → Ix k r → ℂ
  | Sum.inl a, Sum.inl b => A a b
  | Sum.inl a, Sum.inr (Sum.inl j) => B a j
  | Sum.inl a, Sum.inr (Sum.inr b) => C a b
  | Sum.inr (Sum.inl _), Sum.inl _ => 0
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inl c) => if j = c then 1 else 0
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr b) => E j b
  | Sum.inr (Sum.inr _), Sum.inl _ => 0
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr b) => F a b
def mkM (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ) : Mx k r :=
  fun i j => blk A B C E F ((posE k r).symm i) ((posE k r).symm j)
section mk
variable (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin (k + 1)) ℂ) (C : Matrix (Fin r) (Fin r) ℂ)
    (E : Matrix (Fin (k + 1)) (Fin r) ℂ) (F : Matrix (Fin r) (Fin r) ℂ)
def LowId (A : Matrix (Fin r) (Fin r) ℂ) : Prop := ∀ a b : Fin r, b ≤ a → A a b = if a = b then 1 else 0
end mk
abbrev UP (r : ℕ) := {p : Fin r × Fin r // p.1 < p.2}
abbrev CI (k r : ℕ) := UP r ⊕ ((Fin r × Fin (k + 1)) ⊕ UP r)
def cA (x : CI k r → ℂ) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  if h : a < b then x (Sum.inl ⟨(a, b), h⟩) else if a = b then 1 else 0
def cB (x : CI k r → ℂ) : Matrix (Fin r) (Fin (k + 1)) ℂ := fun a j => x (Sum.inr (Sum.inl (a, j)))
def cK (x : CI k r → ℂ) (s : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ := fun a b =>
  if h : a < b then x (Sum.inr (Sum.inr ⟨(a, b), h⟩))
  else if h' : b < a then -star (x (Sum.inr (Sum.inr ⟨(b, a), h'⟩))) else (s a : ℂ) * Complex.I
def cF (x : CI k r → ℂ) : Matrix (Fin r) (Fin r) ℂ := (cA x).adjugateᴴ
def cE (x : CI k r → ℂ) : Matrix (Fin (k + 1)) (Fin r) ℂ := -(dD k * ((cB x)ᴴ * cF x))
def cM (x : CI k r → ℂ) (s : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  cK x s - (1 / 2 : ℂ) • ((cE x)ᴴ * dD k * cE x)
def cC (x : CI k r → ℂ) (s : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ := cA x * cM x s
def phi0 (x : CI k r → ℂ) (s : Fin r → ℝ) : Mx k r := mkM (cA x) (cB x) (cC x s) (cE x) (cF x)
def mof (g : Mx k r) : Matrix (Fin r) (Fin r) ℂ := (bF g)ᴴ * bC g
def kof (g : Mx k r) : Matrix (Fin r) (Fin r) ℂ := fun a b => (mof g a b - star (mof g b a)) / 2
def psiC (g : Mx k r) : CI k r → ℂ
  | Sum.inl p => g (eI k r p.1.1) (eI k r p.1.2)
  | Sum.inr (Sum.inl q) => g (eI k r q.1) (wI k r q.2)
  | Sum.inr (Sum.inr p) => kof g p.1.1 p.1.2
def psiR (g : Mx k r) : Fin r → ℝ := fun a => (mof g a a).im
end WlocSk.NB


