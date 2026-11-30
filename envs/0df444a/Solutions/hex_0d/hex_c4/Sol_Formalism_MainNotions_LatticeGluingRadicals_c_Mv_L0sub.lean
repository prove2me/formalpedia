-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.c_Mv_L0sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:32.498546+00:00
-- url     : https://prove2.me/submissions/30d45ad2-90cd-47f4-b699-0c06cd60cdc4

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
import Theorems.hex_b2.hex_05.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Mv_orthX
import Theorems.hex_5e.hex_ed.Thm_Formalism_MainNotions_LatticeGluingRadicals_c_Mv_Lrep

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
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {G G' : LFlag S r T'} {γ : S.V ≃ₗ[E] S.V} (h : c_Mv Λ G G' γ) {x : S.V}
    (hx : x ∈ L0sub Λ G) : γ x ∈ L0sub Λ G' := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine ⟨⟨?_, c_Mv_orthX h h2⟩, ?_⟩
  · obtain ⟨l, hl, ξ, hξ, rfl⟩ := Submodule.mem_sup.1 h1
    rw [map_add]
    exact Submodule.add_mem_sup (c_Mv_Lrep h hl) (h.2.2.1 ξ hξ)
  · show S.hT G'.fl.z (γ x) = 0
    rw [← h.2.2.2.2, h.1]; exact h3
end Formalism.MainNotions.LatticeGluingRadicals
