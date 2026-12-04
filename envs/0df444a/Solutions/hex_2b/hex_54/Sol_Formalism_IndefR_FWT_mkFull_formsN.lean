-- Prove2me | solution 1 for Formalism.IndefR.FWT.mkFull_formsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:46:36.854662+00:00
-- url     : https://prove2.me/submissions/84d9631d-8d75-49f7-b512-394e0a9eaaf2

import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Theorems.hex_d4.hex_90.Thm_Formalism_IndefR_FWT_mkFull_of
import Theorems.hex_45.hex_a3.Thm_Formalism_IndefR_FWT_mem_MK_formsN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism Formalism.IndefR Formalism.IndefR.FWT
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1))
  (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec) (n : Fin D.R.m → ℕ)
namespace Formalism.IndefR.FWT
theorem _root_.solution (hl : LatFull T κ) {i : Fin D.R.m} {m : ℕ} (hb : HasB T.Q.c.F (Cu T κ i) m) :
    (formsN T R κ v₀ i m).MKFull :=
  mkFull_of _ (crdOr T.Q.c.F D.what₂.LL (Cu T κ i) m) rfl (fun x => (mem_MK_formsN T R κ v₀ hb x).trans
    (exists_congr fun _ => and_congr ⟨fun h la v hv => h la ⟨v, hv⟩, fun h la y => h la y.1 y.2⟩ Iff.rfl)) (hl i)
end Formalism.IndefR.FWT
