-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.h_latDet_Psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:53:26.658676+00:00
-- url     : https://prove2.me/submissions/2f4cb1b3-aa0f-4f87-b603-8b5e8141c274

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_1d.hex_af.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_orth_anti
import Theorems.hex_91.hex_3a.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_X_iso
import Theorems.hex_3c.hex_88.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_span_le
import Theorems.hex_fb.hex_ca.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_latDet_shift
import Theorems.hex_0e.hex_7a.Thm_Formalism_MainNotions_LatticeGluingRadicals_h_Psi_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} {g : ℕ}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k) {Hs Θs : Submodule E S.V}
    (hH : Hs ≤ orth S (Xplus F)) (hHX0 : Hs ⊓ Xsp F = ⊥) (hΘ : Θs ≤ Hs)
    (hΘX : Θs ⊔ Xsp F = Th Λ F F' F'' β ⊔ Xsp F) {L : Submodule (𝓞 E) S.V} (hL : L ≤ toO S Hs) :
    latDet S (Psi Λ F F' F'' β W L) = latDet S (h_Pr L Hs Θs) := by
  have hHX : Hs ≤ orth S (Xsp F) := hH.trans (c_orth_anti (c_X_le_Xplus F))
  have hWX : W ≤ orth S (Xsp F) := by
    refine le_trans ?_ (c_orth_anti (c_X_le_Xplus F))
    rw [← hW.1]; exact le_sup_left
  have hPW : Psi Λ F F' F'' β W L ≤ toO S W := by
    unfold Psi
    rw [Submodule.span_le]
    rintro s ⟨x, -, hs, -⟩
    exact hs.1
  have hPrH : h_Pr L Hs Θs ≤ toO S Hs := fun x hx => hx.2.1
  refine h_latDet_shift (c_X_iso F) (hPW.trans hWX) ?_ (hPrH.trans hHX) ?_ (h_Psi_sat hW hH hΘ hΘX hL)
  · rw [eq_bot_iff, ← hW.2.1]
    exact inf_le_inf_right _ (h_span_le hPW)
  · rw [eq_bot_iff, ← hHX0]
    exact inf_le_inf_right _ (h_span_le hPrH)
end Formalism.MainNotions.LatticeGluingRadicals
