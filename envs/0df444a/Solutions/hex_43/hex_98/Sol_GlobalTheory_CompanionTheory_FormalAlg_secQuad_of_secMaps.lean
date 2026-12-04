-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.secQuad_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:21.427508+00:00
-- url     : https://prove2.me/submissions/2747292d-f49d-4cd0-b396-7a21b587f226

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_6e.hex_06.Thm_GlobalTheory_Cartier_ext_germ
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_5c.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_mem_of_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {X : Scheme.{0}} {A B : LB X} (hB : B.IsLB) (w : LB.Iso A B) {a₁ a₂ a₃ a₄ : A.Sec}
    {b₁ b₂ b₃ b₄ : B.Sec} (h₁ : SecMaps w a₁ b₁) (h₂ : SecMaps w a₂ b₂) (h₃ : SecMaps w a₃ b₃)
    (h₄ : SecMaps w a₄ b₄) (h : ∀ c, b₁.f c * b₂.f c = b₃.f c * b₄.f c) (c : A.ι) :
    a₁.f c * a₂.f c = a₃.f c * a₄.f c := by
  refine ext_germ fun x hx => ?_
  obtain ⟨p, hp⟩ := LB.mem_of_cover hB x
  have hm : x ∈ B.U p ⊓ A.U c := ⟨hp, hx⟩
  have g := fun (b : B.Sec) (a : A.Sec) (hh : SecMaps w a b) => by
    have := congrArg (X.presheaf.germ (B.U p ⊓ A.U c) x hm).hom (hh (p, c))
    rwa [map_mul, germ_resG, germ_resG] at this
  have e := congrArg (X.presheaf.germ (B.U p) x hp).hom (h p)
  rw [map_mul, map_mul, g _ _ h₁, g _ _ h₂, g _ _ h₃, g _ _ h₄] at e
  have u : IsUnit ((X.presheaf.germ (B.U p ⊓ A.U c) x hm).hom
      ((@id (Γ(X, B.U p ⊓ A.U c)ˣ) (w.s (p, c)) : Γ(X, B.U p ⊓ A.U c)))) := (Units.isUnit _).map _
  rw [map_mul, map_mul]
  have e' : ((X.presheaf.germ (B.U p ⊓ A.U c) x hm).hom
      ((@id (Γ(X, B.U p ⊓ A.U c)ˣ) (w.s (p, c)) : Γ(X, B.U p ⊓ A.U c)))) ^ 2 *
      ((X.presheaf.germ _ x hx).hom (a₁.f c) * (X.presheaf.germ _ x hx).hom (a₂.f c)) =
      ((X.presheaf.germ (B.U p ⊓ A.U c) x hm).hom
      ((@id (Γ(X, B.U p ⊓ A.U c)ˣ) (w.s (p, c)) : Γ(X, B.U p ⊓ A.U c)))) ^ 2 *
      ((X.presheaf.germ _ x hx).hom (a₃.f c) * (X.presheaf.germ _ x hx).hom (a₄.f c)) := by
    linear_combination e
  exact (u.pow 2).mul_left_cancel e'
end GlobalTheory.CompanionTheory.FormalAlg
