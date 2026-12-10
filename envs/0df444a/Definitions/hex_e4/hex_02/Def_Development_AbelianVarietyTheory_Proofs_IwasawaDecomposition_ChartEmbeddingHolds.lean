-- Prove2me | Definitions.hex_e4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:03:44.182583+00:00
-- url     : https://prove2.me/theorems/e4028cec-9970-5ae3-a190-b7a9f4040e1f
-- title:
--   Chart Embedding Holds
-- statement:
--   Definitions and structural lemmas for Chart Embedding Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartEmbeddingHolds.lean

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open Formalism.MainNotions.DIV.Cons (SCF intO)
namespace GlobalTheory.LocM.Cht.EmbExt
def ballPre {Ω C : Type} [Field Ω] [NormedField C] [IsUltrametricDist C] (ι : Ω →+* C) : ValuationSubring Ω where
  toSubring := (intO C).comap ι
  mem_or_inv_mem' x := by
    change ‖ι x‖ ≤ 1 ∨ ‖ι x⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv]
    rcases le_total ‖ι x‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
def idl (F : Type) {Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (A : ValuationSubring Ω) : Ideal (𝓞 F) :=
  (ReciprocityTheory.Gal.primeBelow (F := F) A).under (𝓞 F)
end GlobalTheory.LocM.Cht.EmbExt
namespace GlobalTheory.LocM.Cht
end GlobalTheory.LocM.Cht


