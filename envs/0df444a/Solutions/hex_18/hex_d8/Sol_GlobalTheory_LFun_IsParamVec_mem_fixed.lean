-- Prove2me | solution 1 for GlobalTheory.LFun.IsParamVec.mem_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:44:59.035123+00:00
-- url     : https://prove2.me/submissions/40b7e49d-4f4f-4b88-b0d5-acfa42c99e93

import Mathlib
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_4e.hex_46.Thm_GlobalTheory_LFun_mem_fixed_comp_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {σ J L} {h : w.under (𝓞 F) = v} {ρ : Representation ℂ (GLoc σ J v) V} {x : V} {B B' : Multiset ℂˣ}
namespace GlobalTheory.LFun
namespace IsParamVec
theorem _root_.solution (hx : IsParamVec σ J L h ρ x B) : x ∈ fixed ρ (stabLoc σ J L v) := by
  rcases hx with ⟨-, e, he, hx⟩ | ⟨-, c, ϖ, e, α, -, he, hx, -⟩
  · exact (mem_fixed_comp_symm e he.2).1 hx.2.1
  · exact (mem_fixed_comp_symm e he.2.2).1 hx.2.1
end IsParamVec
end GlobalTheory.LFun
