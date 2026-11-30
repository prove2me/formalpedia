-- Prove2me | Definitions.hex_02.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCosetsDetFiniteSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCosetsDetFiniteSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-30T15:32:30.820981+00:00
-- url     : https://prove2.me/theorems/02ab04da-1543-503f-8a30-8a38656ee46b
-- title:
--   Integral Cosets Det Finite Sum
-- statement:
--   Definitions and structural lemmas for Integral Cosets Det Finite Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCosetsDetFiniteSum.lean

import Mathlib
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaExponentHnfGL
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_f1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermiteReductionUnipotent
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardHermiteDataPowerQStatement
import Definitions.hex_9f.hex_7b.Def_Formalism_ArtinHasse_ArtinHasseProofs_SymmSeries
import Theorems.hex_9c.hex_69.Thm_GlobalTheory_T_card_hermite_data_power_q
import Theorems.hex_b0.hex_07.Thm_GroundTheory_Automorphic_Spherical_qF_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic GLnLocal Iwasawa
open scoped ValuativeRel
namespace GlobalTheory.HermCount
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
instance finite_deg (k : ℕ) : Finite {l : Fin n → ℕ // ∑ i, l i = k} := by
  refine Finite.of_injective (fun l => (⟨l.1, Finset.Nat.mem_antidiagonalTuple.2 l.2⟩ :
    (Finset.Nat.antidiagonalTuple n k : Set (Fin n → ℕ)))) ?_
  intro x y h
  have h' := congrArg Subtype.val h
  exact Subtype.ext h'
instance finite_hdata (l : Fin n → ℕ) : Finite (HData F n l) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [GlobalTheory.T.card_hermite_data_power_q F n l]
  exact pow_ne_zero _ (Spherical.qF_pos (F := F)).ne'
instance finite_hdataDeg (k : ℕ) : Finite (HDataDeg F n k) := inferInstance
end GlobalTheory.HermCount


