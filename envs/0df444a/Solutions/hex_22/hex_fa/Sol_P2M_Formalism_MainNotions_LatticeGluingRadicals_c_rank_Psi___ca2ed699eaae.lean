-- Prove2me | solution 1 for P2M_Formalism_MainNotions_LatticeGluingRadicals_c_rank_Psi___ca2ed699eaae
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:13:09.943752+00:00
-- url     : https://prove2.me/submissions/dcc1ce73-7f7b-45b8-bd08-bed75e7cc93b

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
import Theorems.hex_2f.hex_d3.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_Hp
import Theorems.hex_1f.hex_de.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_orthXplus
import Theorems.hex_1f.hex_b4.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Hp_X
import Theorems.hex_0a.hex_b9.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___le_Hp_30e5666f760f
import Theorems.hex_4a.hex_64.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th
import Theorems.hex_ab.hex_36.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_finrank_Th___48b78e38b5e1
import Theorems.hex_aa.hex_a7.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_La_mult
import Theorems.hex_c4.hex_1e.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_rank_Psi_gen
import Theorems.hex_16.hex_69.Thm_P2M_Formalism_MainNotions_LatticeGluingRadicals_c_Th___sup_X_694fc6f85313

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
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
variable (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
variable {Λ g}
variable {F : LFlag S r T} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution (hΛ : Submodule.IsLattice E Λ) (hU' : HU Λ F F') (hN' : HNd F F')
    (hU'' : HU Λ F F'') (hN'' : HNd F F'')
    (hPos : PosX F) {W : Submodule E S.V} {k : ℕ} (hW : WHypG F W k)
    (h2 : finrank E (Hp Λ F F'') = k - 1) :
    finrank E (spanE S (Psi Λ F F' F'' β W (La Λ g F F''))) = s0 Λ F F' F'' β k - 1 := by
  have := c_rank_Psi_gen (Λ := Λ) (F' := F') (F'' := F'') (β := β) hPos hW (Hp Λ F F'')
    (Th'' Λ F F' F'' β) (La Λ g F F'') (fun x hx => c_La_Hp Λ g hx)
    (fun x hx => c_La_mult hΛ hU'' hx) c_Th''_le_Hp c_Th''_sup_X (c_Hp_orthXplus Λ hU'')
    (fun x hx hx' => c_Hp_X Λ hU'' hN'' hx hx')
  have e : finrank E (Th'' Λ F F' F'' β) = finrank E (Th Λ F F' F'' β) := by
    rw [c_finrank_Th'' hU' hN', ← c_finrank_Th hU'' hN'']
  unfold s0
  omega
end Formalism.MainNotions.LatticeGluingRadicals
