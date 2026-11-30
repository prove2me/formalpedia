-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.double_span_orth_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:27.461904+00:00
-- url     : https://prove2.me/submissions/dde75ab7-e0cf-4c62-96c9-f2b30f8b7118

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
import Theorems.hex_c3.hex_85.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_mem_orth
import Theorems.hex_13.hex_eb.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_span_two
import Theorems.hex_19.hex_2b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_gramNondeg
import Theorems.hex_fa.hex_8f.Thm_Formalism_MainNotions_LatticeGluingRadicals_finrank_double_span
import Theorems.hex_54.hex_3b.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_frame_indep
import Theorems.hex_84.hex_29.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_finrank_Xplus
import Theorems.hex_7d.hex_e5.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_perpCompl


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
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {T T' : E} (F : LFlag S r T) (F' : LFlag S r T') (hG : Gval F F' ≠ 0)
    (u : S.V) (hu : u ∈ U2 F F') :
    ∃ p ∈ U2 F F' ⊓ orth S (Xplus F), ∃ p' ∈ U2 F F' ⊓ orth S (Xplus F'), u = p + p' := by
  have hgn := a_gramNondeg F F' hG
  rw [a_span_two] at hgn
  have hI := a_frame_indep F F' hgn.1
  have hle : Xplus F ≤ U2 F F' := le_sup_left
  have hle' : Xplus F' ≤ U2 F F' := le_sup_right
  have key := Formalism.HermitianLatticeCounting.Final.LocalIntegralStructure.perpCompl E (U2 F F') (starRingEnd E)
    (fun x => starRingEnd_self_apply x) (S.hT.flip.domRestrict₁₂ (U2 F F') (U2 F F'))
    (fun x hx => Subtype.ext (hgn.2.2.1 x x.2 (fun y hy => hx ⟨y, hy⟩)))
    (fun x hx => Subtype.ext (hgn.2.2.2 x x.2 (fun y hy => hx ⟨y, hy⟩)))
    r ((Xplus F).comap (U2 F F').subtype) ((Xplus F').comap (U2 F F').subtype)
    (finrank_double_span F F' hG)
    (by rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq, a_finrank_Xplus F hI.1])
    (by rw [(Submodule.comapSubtypeEquivOfLe hle').finrank_eq, a_finrank_Xplus F' hI.2])
    (by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
      exact Submodule.mem_sup.2 ⟨⟨a, hle ha⟩, ha, ⟨a', hle' ha'⟩, ha', rfl⟩)
  have htop : (⟨u, hu⟩ : U2 F F') ∈ Formalism.HermitianLatticeCounting.LocalIntegralStructure.perpR (S.hT.flip.domRestrict₁₂ (U2 F F') (U2 F F'))
      ((Xplus F).comap (U2 F F').subtype) ⊔
      Formalism.HermitianLatticeCounting.LocalIntegralStructure.perpR (S.hT.flip.domRestrict₁₂ (U2 F F') (U2 F F'))
      ((Xplus F').comap (U2 F F').subtype) := by
    rw [key.2.2.sup_eq_top]; trivial
  obtain ⟨p, hp, p', hp', hpp⟩ := Submodule.mem_sup.1 htop
  refine ⟨p, ⟨p.2, ?_⟩, p', ⟨p'.2, ?_⟩, ?_⟩
  · refine (a_mem_orth _ _).2 ?_
    intro a ha
    have := (Submodule.mem_iInf _).1 hp ⟨⟨a, hle ha⟩, ha⟩
    have h2 : S.hT (p : S.V) a = 0 := this
    rw [a_herm, h2, star_zero]
  · refine (a_mem_orth _ _).2 ?_
    intro a ha
    have := (Submodule.mem_iInf _).1 hp' ⟨⟨a, hle' ha⟩, ha⟩
    have h2 : S.hT (p' : S.V) a = 0 := this
    rw [a_herm, h2, star_zero]
  · exact (congrArg Subtype.val hpp).symm
end Formalism.MainNotions.LatticeGluingRadicals
