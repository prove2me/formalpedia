-- Prove2me | solution 1 for GlobalTheory.FrameMove.exists_move_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:34:24.556853+00:00
-- url     : https://prove2.me/submissions/7fd7a6a1-c8fb-4e7f-9d82-4e909a2bb544

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Definitions.hex_f8.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BadPlacesGoodCoefficients
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_04.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSConjGen
import Definitions.hex_a4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OToSAlgebraMap
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralAdelicElementExists
import Theorems.hex_d4.hex_ab.Thm_GlobalTheory_FrameMove_exists_glue
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_FrameMove_exists_rev
import Theorems.hex_fe.hex_32.Thm_GlobalTheory_FrameMove_conj_gram_sub
import Theorems.hex_9b.hex_01.Thm_GlobalTheory_FrameMove_bc_conj_zero
import Theorems.hex_4d.hex_ea.Thm_GlobalTheory_FrameMove_bc_conj_one
import Theorems.hex_eb.hex_94.Thm_GlobalTheory_FrameMove_bc_inv_apply
import Theorems.hex_b0.hex_23.Thm_GlobalTheory_FrameMove_redFn_move
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_05.Thm_GlobalTheory_AdeleIdem_exists_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameMove
open Formalism.UG (bc cT)
namespace GlobalTheory.FrameMove
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (σ : E ⊗[F] Formalism.L2.Herm.Af F →+* E ⊗[F] Formalism.L2.Herm.Af F) (J : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (G : GL (Fin n) (Formalism.L2.Herm.intAf F E))
    (hG : (intGL F E n G).val = cT σ β.val * J * β.val) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ y : GL (Fin n) (Formalism.L2.Herm.intAf F E), ∀ x ∈ Formalism.UG.UJ σ J, x ∈ St β →
      ∀ (w' : Pl E) (v : HeightOneSpectrum (𝓞 F)), w'.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal →
      (v ∉ S → redFn (β * intGL F E n y) w' x = redFn β w' x) ∧
      (v ∈ S → ∀ (i j : Fin n), ∃ s t : Formalism.L2.Herm.intAf F E, t.1 = σ s.1 ∧
        (redFn (β * intGL F E n y) w' x).val i j = resS F w' t ∧
        ∀ w : Pl E, ((redFn β w x)⁻¹).val j.rev i.rev = resS F w s) := by
  obtain ⟨ε, hε, hres⟩ := GlobalTheory.AdeleIdem.exists_idem F E S
  obtain ⟨W, hW⟩ := exists_rev (Formalism.L2.Herm.intAf F E) n
  obtain ⟨y, hy⟩ := exists_glue ε hε (G⁻¹ * W)
  refine ⟨y, ?_⟩
  intro x hxU hx w' v hv
  obtain ⟨h, hh⟩ := hx
  subst hh
  refine ⟨fun hS => ?_, fun hS i j => ⟨_, _, conj_gram_sub σ _ J β G h hG hxU i.rev j.rev, ?_, fun w => ?_⟩⟩
  · rw [redFn_move, redFn_frGL, bc_conj_zero hy _ ((hres w' v hv).2 hS)]
  · rw [redFn_move, bc_conj_one hW hy _ ((hres w' v hv).1 hS)]
  · rw [redFn_frGL, bc_inv_apply]
end GlobalTheory.FrameMove
