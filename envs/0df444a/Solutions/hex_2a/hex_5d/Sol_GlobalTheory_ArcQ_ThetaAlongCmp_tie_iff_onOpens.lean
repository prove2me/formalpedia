-- Prove2me | solution 1 for GlobalTheory.ArcQ.ThetaAlongCmp.tie_iff_onOpens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:19:24.585967+00:00
-- url     : https://prove2.me/submissions/d147297c-c1b8-454d-8055-458407c76183

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
import Theorems.hex_82.hex_76.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_exists_section_of_h0
import Theorems.hex_f9.hex_fc.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_tie_iff_thru
import Theorems.hex_c9.hex_96.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_onOpens_iff_thru
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)
namespace GlobalTheory.ArcQ.ThetaAlongCmp
theorem _root_.solution (hG : Out.GlobalFnsSt) (hx : x = u ≫ p) (hu : u ≫ q = f ≫ χ) (e₁ : m1.φ = m.φ ≫ n0.φ)
    (e₂ : m.φ ≫ n1.φ = m2.φ ≫ n2.φ) (L : RigLB t.G) (hL : L = t.PP) (Q : Out.H0 L.L 1 → Prop)
    (s : LB.Sec (PPx x)) :
    (∃ θ : LB.Sec t.PP.L, (∃ (σ : Out.H0 L.L 1) (θ' : LB.Sec L.L), Q σ ∧ SectionOfLineBundleOne σ θ' ∧ HEq θ θ') ∧ Comparison₂ m1 m2 θ s) ↔
      ∃ (σ : Out.H0 L.L 1) (g₁ : Gx x ⟶ t₁.G.left) (g₂ : Gx x ⟶ t.G.left) (w₂ : LB.Iso L.L (T.PP.L.pull n2.φ))
        (w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ)) (w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)),
        Q σ ∧ g₁ ≫ n0.φ = (snd (Over.mk x) Xo.univ.t.G).left ∧
        g₁ ≫ t₁.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ u ∧
        g₂ ≫ n2.φ = g₁ ≫ n1.φ ∧ g₂ ≫ t.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ f ∧
        IsRigIso n2.cm L T.PP w₂ ∧ IsRigIso n1.cm t₁.PP T.PP w₁ ∧ IsRigIso n0.cm t₁.PP Xo.univ.t.PP w₀ ∧
        OnOpens n0 n1 n2 L g₁ g₂ w₀ w₁ w₂ σ s := by
  subst hL
  obtain ⟨h, hφ, hh, hg, hg'⟩ := exists_inv m1
  have a₁ : (h ≫ m.φ) ≫ n0.φ = (snd (Over.mk x) Xo.univ.t.G).left := by rw [Category.assoc, ← e₁, hφ]
  have a₂ : (h ≫ m.φ) ≫ t₁.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ u := by
    rw [Category.assoc, m.cart.1.w, ← Category.assoc, hh]
  have a₃ : (h ≫ m2.φ) ≫ n2.φ = (h ≫ m.φ) ≫ n1.φ := by rw [Category.assoc, Category.assoc, e₂]
  have a₄ : (h ≫ m2.φ) ≫ t.G.hom = (fst (Over.mk x) Xo.univ.t.G).left ≫ f := by
    rw [Category.assoc, m2.cart.1.w, ← Category.assoc, hh]
  constructor
  · rintro ⟨θ, ⟨σ, θ', hQ, hσ, he⟩, hT⟩
    cases he
    obtain ⟨w₀, r₀⟩ := exists_rigIso n0
    obtain ⟨w₁, r₁⟩ := exists_rigIso n1
    obtain ⟨w₂, r₂⟩ := exists_rigIso n2
    exact ⟨σ, h ≫ m.φ, h ≫ m2.φ, w₂, w₁, w₀, hQ, a₁, a₂, a₃, a₄, r₂, r₁, r₀,
      (onOpens_iff_thru m1 m2 n0 n1 n2 m e₁ e₂ hφ hg hg' hσ s).2
        ((tie_iff_thru m1 m2 n0 n1 n2 m hG hx hu e₁ e₂ r₀ r₁ r₂ θ s).1 hT)⟩
  · rintro ⟨σ, g₁, g₂, w₂, w₁, w₀, hQ, b₁, b₂, b₃, b₄, r₂, r₁, r₀, hO⟩
    obtain rfl : g₁ = h ≫ m.φ := n0.cart.1.hom_ext (b₁.trans a₁.symm) (b₂.trans a₂.symm)
    obtain rfl : g₂ = h ≫ m2.φ := n2.cart.1.hom_ext (b₃.trans a₃.symm) (b₄.trans a₄.symm)
    obtain ⟨θ, hσ⟩ := exists_section_of_h0 σ
    exact ⟨θ, ⟨σ, θ, hQ, hσ, HEq.rfl⟩, (tie_iff_thru m1 m2 n0 n1 n2 m hG hx hu e₁ e₂ r₀ r₁ r₂ θ s).2
      ((onOpens_iff_thru m1 m2 n0 n1 n2 m e₁ e₂ hφ hg hg' hσ s).1 hO)⟩
end GlobalTheory.ArcQ.ThetaAlongCmp
