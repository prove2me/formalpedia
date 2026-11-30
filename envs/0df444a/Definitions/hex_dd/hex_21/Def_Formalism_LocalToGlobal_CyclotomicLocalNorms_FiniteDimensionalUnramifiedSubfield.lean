-- Prove2me | Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- name    : Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:26:42.099363+00:00
-- url     : https://prove2.me/theorems/dd216dc7-ee36-5e0b-9eb8-6a903f4ff0e6
-- title:
--   Finite Dimensional Unramified Subfield
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Unramified Subfield, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Theorems.hex_71.hex_e3.Thm_Formalism_L2_LocGap_Gal_normal_of_le_Kur

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
theorem unramified_subfield_le_maxUnramified (K : FinExt l) : K0 K ≤ MaximalUnramifiedExtension l := inf_le_right
instance finiteDimensional_unramified_subfield (K : FinExt l) : FiniteDimensional ℚ_[l] ↥(K0 K) := by
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have hle : K0 K ≤ K.1 := inf_le_left
  exact Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
instance normal_unramified_subfield (K : FinExt l) : Normal ℚ_[l] ↥(K0 K) :=
  normal_of_le_Kur (finiteDimensional_unramified_subfield K) (unramified_subfield_le_maxUnramified K)
instance neZero_finrank_maxUnramifiedSubfield (K : FinExt l) : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) :=
  ⟨Module.finrank_pos.ne'⟩
def σE (K : FinExt l) : ↥(K0 K) ≃ₐ[ℚ_[l]] ↥(K0 K) := (FrobQ l).restrictNormal ↥(K0 K)
def σ (K : FinExt l) : ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K) := (σE K : ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K))
def emb {K LL : FinExt l} (hle : K0 K ≤ LL.1) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :
    ↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1 :=
  (IntermediateField.inclusion hle).comp ((σE K ^ (-i).val : ↥(K0 K) ≃ₐ[ℚ_[l]] ↥(K0 K)) :
    ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K))
end Formalism.L2.LocGap.Gal


