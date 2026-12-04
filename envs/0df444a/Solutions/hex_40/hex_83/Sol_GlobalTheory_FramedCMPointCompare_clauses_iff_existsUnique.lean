-- Prove2me | solution 1 for GlobalTheory.FramedCMPointCompare.clauses_iff_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:52:40.627862+00:00
-- url     : https://prove2.me/submissions/31252fd4-06cb-4db5-91e6-d4168b7b3909

import Mathlib
import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_ef.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_EvidentLattices_LatticeLetterSources
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedSectionCorrespondenceExistsUniqueNonva
import Definitions.hex_d0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeEqSpanHostIdealSmul
import Definitions.hex_a2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ClausesIffExistsUnique
import Theorems.hex_2d.hex_34.Thm_GlobalTheory_FramedCMPointCompare_existsUnique_iso
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_FramedCMPointCompare_clauses_iff
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_64.hex_bd.Thm_GlobalTheory_Serre_IsTensor_existsUnique_iso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.abelian₂ Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.FD (Data DataX Frame LamBasis fdeg)
open GlobalTheory.SecTransport GlobalTheory.SecTieEx
open GlobalTheory GlobalTheory.FramedCMPointCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l}
variable {D : D7}
namespace GlobalTheory.FramedCMPointCompare
theorem _root_.solution (T : Core D) (j : ℕ) (La : ℝ) (k : (T.U j T.σ₀).Comp)
    (x₀ : ((T.U j T.σ₀).X k).dom) :
    letI := T.Q.H.starRing
    ∀ (o : LamObj T.Q.c (T.Q.Dw j).p (T.Q.Dw j).q) (L : IndefiniteRowSideFullHecke.LatticeLetterSources.LamLetters o) (σ : o.K₁ →+* ℂ)
      (y : FrPt (T.Q.Xo j) T.Q.c o.K₁) (ψ : o.xB.P.A.left ⟶ (T.Q.Xo j).univ.t.G.left),
      IndefiniteRowSideFullHecke.LatticeLetterSources.LamPtClauses (T.U j T.σ₀) k x₀ La o L σ y ψ ↔
        ∃! p : (o.K₁ →ₐ[T.Q.c.F] CAt T.σ₀) × (o.xB.P.A ≅ Over.mk (gxSnd y.x)),
          (embEquiv T.σ₀ o.K₁ p.1).1 = σ ∧ p.2.hom.left ≫ gxFst y.x = ψ ∧
            LamPtClauses T j La k x₀ o ((lettersEquiv o).symm L) p.1 y p.2 := by
  letI := T.Q.H.starRing
  intro o L σ y ψ
  obtain ⟨L, rfl⟩ := (lettersEquiv o).surjective L
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨eY, rfl, hu⟩ := existsUnique_iso h.2.2.2.2.1.1.1
    refine ⟨((embEquiv T.σ₀ o.K₁).symm ⟨σ, h.2.2.2.1⟩, eY), ⟨rfl, rfl, (clauses_iff T j La k x₀ o L _ y eY).2 h⟩, ?_⟩
    rintro ⟨σ', e'⟩ ⟨h₁, h₂, -⟩
    exact Prod.ext ((Equiv.eq_symm_apply _).2 (Subtype.ext h₁)) (hu e' h₂)
  · rintro ⟨⟨σ₁, eY⟩, ⟨rfl, rfl, h⟩, -⟩
    exact (clauses_iff T j La k x₀ o L σ₁ y eY).1 h
end GlobalTheory.FramedCMPointCompare
