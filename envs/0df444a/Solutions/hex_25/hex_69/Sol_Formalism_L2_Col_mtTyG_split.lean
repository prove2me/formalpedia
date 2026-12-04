-- Prove2me | solution 1 for Formalism.L2.Col.mtTyG_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:35.554416+00:00
-- url     : https://prove2.me/submissions/2ff679fd-c3e0-4170-9b3e-2c0aecb295b3

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Theorems.hex_e5.hex_fb.Thm_Formalism_L2_Col_HPar_split
import Theorems.hex_d0.hex_5b.Thm_Formalism_L2_Col_lamK_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) (w : {w // w ∈ Pr.vGs}) :
    Lev.Split (diagEmb _ (r_le_nV R)) (mtTyG Ch P j w) (mtTyK Ch j w) (P w).inv := by
  have e : mtTyK Ch j w =
      (⟨HK R.nV _ R.r [R.t], lamK (fun _ => chiAt Ch w (j - 1)) R.nV R.r [R.t]⟩ : Lev _ X.K R.nV).inv :=
    congrArg (Lev.mk (HK R.nV (𝓞 X.E ⧸ w.1.asIdeal) R.r [R.t])) (lamK_inv (fun _ => chiAt Ch w (j - 1)) R.r [R.t])
  rw [e]
  exact (HPar_split (r_le_nV R) [R.t] (P w).H (P w).lam fun _ => chiAt Ch w (j - 1)).inv
end Formalism.L2.Col
