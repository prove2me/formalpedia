-- Prove2me | solution 1 for GlobalTheory.GalHyps.Model.isLAdicCharOf_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:19:54.317898+00:00
-- url     : https://prove2.me/submissions/aae5e3ca-e74a-44a0-b9a3-913d6299d4b6

import Mathlib
import Definitions.hex_5f.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedGaloisRepPublished_da19d98d5139afde
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Definitions.hex_40.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsPolarizedOne_b0da6ee50de5d1d5
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_b8.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsLAdicCharOfUnique_2a51a1e59e9bcb5d
import Theorems.hex_5d.hex_4c.Thm_GlobalTheory_GalHyps_Model_isAlgPos_unique
import Theorems.hex_73.hex_83.Thm_GlobalTheory_GalHyps_Model_isAlgClosure_real
import Theorems.hex_d1.hex_9d.Thm_GlobalTheory_HeckeGal_IsLAdicOf_eq_of_isGlobalArtin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalHyps GlobalTheory.GalHyps.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
namespace GlobalTheory.GalHyps.Model
theorem _root_.solution {ι : Qbar l ≃+* ℂ} {χ : HChar (maximalRealSubfield E)}
    {μ μ' : G (maximalRealSubfield E) Ω →* (Qbar l)ˣ} (h : IsLAdicCharOf ι χ μ) (h' : IsLAdicCharOf ι χ μ') :
    μ = μ' := by
  obtain ⟨c, art, n, h1, h2, h3⟩ := h
  obtain ⟨c', art', n', h1', h2', h3'⟩ := h'
  obtain rfl := isAlgPos_unique h2 h2'
  have := isAlgClosure_real (E := E) (Ω := Ω)
  exact IsLAdicOf.eq_of_isGlobalArtin h1 h1' c c' h3 h3'
end GlobalTheory.GalHyps.Model
