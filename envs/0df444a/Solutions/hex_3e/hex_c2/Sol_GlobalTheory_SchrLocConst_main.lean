-- Prove2me | solution 1 for GlobalTheory.SchrLocConst.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:20.105123+00:00
-- url     : https://prove2.me/submissions/e1bee0eb-5cd8-4ea1-ac58-f8b388553f20

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerActionLocallyConstant
import Theorems.hex_5a.hex_18.Thm_GlobalTheory_SchrLocConst_schr_isLocallyConstant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open GlobalTheory GlobalTheory.SchrLocConst
open Filter Topology
namespace GlobalTheory.SchrLocConst
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (κ : Type) [Fintype κ] (ψv : AddChar (Fv F v) ℂ),
    (∀ y ∈ v.adicCompletionIntegers F, ψv y = 1) →
    ∀ f ∈ SB (κ → Fv F v), IsLocallyConstant fun u : (κ → Fv F v) × (κ → Fv F v) => schr ψv u f := by
  intro F _ _ v κ _ ψv hψ f hf
  refine schr_isLocallyConstant ψv ?_ f hf
  have ho : IsOpen ((v.adicCompletionIntegers F : Set (Fv F v))) :=
    Valued.isOpen_valuationSubring _
  filter_upwards [ho.mem_nhds (v.adicCompletionIntegers F).zero_mem] with y hy
  exact hψ y hy
end GlobalTheory.SchrLocConst
