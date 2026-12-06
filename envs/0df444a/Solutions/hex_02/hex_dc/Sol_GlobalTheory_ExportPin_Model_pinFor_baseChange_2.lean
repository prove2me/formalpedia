-- Prove2me | solution 2 for GlobalTheory.ExportPin.Model.pinFor_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T19:47:29.292382+00:00
-- url     : https://prove2.me/submissions/5f1353b3-f74b-4b05-b69f-5629f4a84e66

import Mathlib
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_81.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFamilyIffRationalHecke
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ExistsIsHeckeSetting
import Definitions.hex_9c.hex_df.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ZeroDegreeOfPinFor
import Theorems.hex_81.hex_39.Thm_GlobalTheory_ExportPin_Model_reads_unique
import Theorems.hex_ac.hex_c6.Thm_GlobalTheory_ExportPin_Model_hkFR_congr
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.IndefR.NX Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportPin GlobalTheory.ExportPin.Model
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  (Rl : RealDat3 D A3 Ks) (cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd) (S : RatDat D.ntw) (Y : NExpRealS Rl cG S)
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ExportPin.Model
theorem _root_.solution (hL : Rl.toRealDat.toLevCh.Is A3.A.μ0) (hF : Rl.toRealDat.IsFam) (hU : Rl.toRealDat.LUnif)
    (hW : Rl.toRealDat.models_HW) (hC : Covered Rl) (f : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j))
    (hs : ∀ j, 1 ≤ j → j ≤ D.R.m → HeckeStabR S j (f j)) (hf : Reads Rl cG S Y f) :
    PinFor Rl cG S Y (baseChangeOps Rl cG S Y f hs) := by
  intro f' hs' hf'
  refine ⟨fun _ _ _ => 1, fun i j b h1 h2 k P x hP hsp hk => ?_⟩
  have e := hkFR_congr S i j b (hs j h1 h2) (hs' j h1 h2) k P
    (reads_unique Rl cG S Y hL hF hU hW hf hf' j h1 h2 k P hsp (hC i P hP hsp) hk)
  rw [← e, baseChangeOps, dif_pos ⟨h1, h2⟩, LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_symm, Units.val_one, map_one, one_pow, one_smul]
end GlobalTheory.ExportPin.Model
