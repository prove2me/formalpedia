-- Prove2me | Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:39:12.090053+00:00
-- url     : https://prove2.me/theorems/10ae4590-97a9-5416-8706-ce657f13be6c
-- title:
--   Continuous Of Mem
-- statement:
--   Definitions and structural lemmas for Continuous Of Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace GlobalTheory.CoordinateEmbeddingSplits
section General
variable {G : Type} [Mul G]
def Splits (A : Subalgebra ℂ (G → ℂ)) (p : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → G → ℂ), (∀ i, a i ∈ A ∧ b i ∈ A) ∧
    ∀ x k, p (x * k) = ∑ i, a i x * b i k
end General
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (E n) in

abbrev coeffs : Set (infU E n → ℂ) :=
  {f | ∃ (τ : E →+* ℂ) (i : Fin n) (j : Fin n), f = fun x : infU E n => (cEmb τ x.val).val i j}
end GlobalTheory.CoordinateEmbeddingSplits
end


