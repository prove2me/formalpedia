-- Prove2me | solution 1 for GlobalTheory.T.symplectic_datum_torsion_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:32:38.467156+00:00
-- url     : https://prove2.me/submissions/74bb56cd-498d-4afc-a019-ca8580ee3c97

import Mathlib
import Definitions.hex_2b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevel
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelStatement
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Theorems.hex_92.hex_20.Thm_GlobalTheory_ConstTheta_fst_comp_const
import Theorems.hex_0c.hex_34.Thm_GlobalTheory_ConstTheta_tMap_of_const
import Theorems.hex_24.hex_fc.Thm_GlobalTheory_FamRep_tMap_comp
import Theorems.hex_32.hex_4d.Thm_GlobalTheory_SiegUnram_locallyOfFiniteType_of_isQProjOver
import Theorems.hex_0f.hex_6d.Thm_GlobalTheory_SiegUnram_prim_of_tMap
import Theorems.hex_b9.hex_37.Thm_GlobalTheory_SiegUnram_prim_up
import Theorems.hex_87.hex_bd.Thm_GlobalTheory_TangentCriterion_unramified_quasiFinite_of_tangent
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.SiegUnram
open GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
  {s' : S' ⟶ Sp o}
theorem prim_of_isPEL {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {a : J → 𝓞 E}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La} {ρ : o} {t : TObj g k J b s} {τ : SAB H S} {w w' : J} (hw : a w = H.w0)
    (hw' : a w' = H.bar H.w0) (h : IsPEL D a bas ρ t τ) : t.Prim w w' := by
  obtain ⟨e, he, hL, hact, -⟩ := h
  letI := t.ab.comm
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  have h₁ : IsGrpPullback t.A τ.G (𝟙 _) e.inv.left := isGrpPullback_of_iso e.symm
  have ih : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left, e.inv_hom_id, Over.id_left]
  have hL₁ : LBIso t.L (τ.PP.L.pull e.inv.left) :=
    LBIso.chartPull (chartPullSec t.L _ _ ih) (ReciprocityTheory.ChartRestriction.G.Geo.Tor.chartPullPull τ.PP.L _ _ rfl) hL.symm
  have hj : ∀ j, (t.act j).left ≫ e.inv.left = e.inv.left ≫ (τ.act.act (a j)).left := fun j => by
    rw [← Over.comp_left, ← Over.comp_left]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, hact, e.inv_hom_id_assoc]
  refine prim_up h₁ τ.PP.isLB t.isLB hL₁ (hj w) (hj w') ?_ ?_ ?_
  · rw [hw, hw', ← τ.act.add, GlobalTheory.HostModel.cmHost_bar_halfIntegerGenerator, add_sub_cancel, τ.act.one]
  · rw [hw, hw']; exact τ.adj _
  · rw [hw]; exact τ.prim
end GlobalTheory.SiegUnram
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.SiegUnram
open GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
  {s' : S' ⟶ Sp o}
theorem tMap_constPt (L₁ : Out.Laws) (L₂ : Out.Laws2)
    (L₃ : ∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen)
    {K : Type} [Field K] {s : Sp (DualNumber K) ⟶ Sp o} (t : TObj g k J b s) {w w' : J} (prim : t.Prim w w')
    {Y : Scheme.{0}} {G : Over Y} [GrpObj G] {y : Sp (DualNumber K) ⟶ Y} {χ : t.A.left ⟶ G.left}
    (h : IsGrpPullback t.A G y χ) (hy : y = constPt y) : TMap t t (constPt (𝟙 _)) := by
  let q : Sp K ⟶ Sp (DualNumber K) := spMap (TrivSqZeroExt.fstHom K K K).toRingHom
  let r : Sp (DualNumber K) ⟶ Sp K := spMap (algebraMap K (DualNumber K))
  have hqr : q ≫ r = 𝟙 _ := GlobalTheory.ConstTheta.fst_comp_const
  have hy' : y = r ≫ q ≫ y := hy
  obtain ⟨t₀, io, c₁, c₂, c₃, c₄⟩ := GlobalTheory.tObj_pull o g k J b _ _ s (q ≫ s) q t rfl
  have h₀ : IsGrpPullback t₀.A G (q ≫ y) (io ≫ χ) := c₁.comp h
  let ψ : t.A.left ⟶ t₀.A.left := h₀.1.lift χ (t.A.hom ≫ r) (by rw [h.1.w, Category.assoc, ← hy'])
  have i₁ : ψ ≫ io ≫ χ = χ := h₀.1.lift_fst _ _ _
  have i₂ : ψ ≫ t₀.A.hom = t.A.hom ≫ r := h₀.1.lift_snd _ _ _
  have k₀ : IsGrpPullback t.A t₀.A r ψ := h₀.cancel (h.congr hy' i₁.symm) i₂
  have k₁ : io ≫ ψ = 𝟙 _ := by
    apply h₀.1.hom_ext
    · rw [Category.assoc, i₁, Category.id_comp]
    · rw [Category.assoc, i₂, ← Category.assoc, c₁.1.w, Category.assoc, hqr, Category.id_comp, Category.comp_id]
  have T₁ := GlobalTheory.ConstTheta.tMap_of_const L₁ L₂ L₃ o g k J b w w' K _ _ t t₀ io ψ prim c₁ c₂ c₃ c₄ k₀ k₁
  have T₂ := tMap_comp T₁ ⟨io, c₁, c₂, c₃, c₄⟩
  unfold constPt
  rw [Category.comp_id]
  exact T₂
end GlobalTheory.SiegUnram
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.SiegUnram
open GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
  {s' : S' ⟶ Sp o}
theorem formallyUnramified_and_locallyQuasiFinite : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)) (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TMap tT t f → TSieg bas bas' tT c → u ≫ pullback.snd _ _ = sT → SiegPB c Ag.univ (u ≫ pullback.fst _ _) → FormallyUnramified u ∧ LocallyQuasiFinite u := by
  intro L₁ L₂ L₃ E _ _ _ H D g J _ a w w' bas _ _ hw hw' _ k o _ b em ρ _ _ _ _ _ _ X s t τ hrep hpel p Ag _ _ _ bas' _
    O _ i z bb _ _ _ T sT f hT tT c u hm ⟨e, he, _⟩ hu ⟨φ, _, hφ, _⟩
  have h₁ := locallyOfFiniteType_of_isQProjOver hrep.qproj
  have h₂ : LocallyOfFiniteType (u ≫ pullback.snd _ _) := by
    rw [hu]; exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hT h₁
  refine GlobalTheory.TangentCriterion.unramified_quasiFinite_of_tangent _ _ u (locallyOfFiniteType_of_comp u (pullback.snd _ _)) fun K _ x hx => ?_
  have hc : ∀ {Y Z : Scheme.{0}} (y : Sp (DualNumber K) ⟶ Y) (v : Y ⟶ Z), constPt y ≫ v = constPt (y ≫ v) :=
    fun y v => by simp only [constPt, Category.assoc]
  obtain ⟨tx, Tx⟩ := GlobalTheory.tObj_pull o g k J b _ _ _ _ x tT rfl
  obtain ⟨ψ, hψ, -⟩ := id Tx
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  have g₁ := (hψ.comp (isGrpPullback_of_iso e.symm)).comp hφ
  have Tf := tMap_comp Tx hm
  have T₁ := tMap_constPt L₁ L₂ L₃ tx (prim_of_tMap Tf (prim_of_isPEL hw hw' hpel)) g₁ (by
    rw [Category.comp_id, ← hc, ← Category.assoc, hx, Category.assoc])
  have T₂ := tMap_comp T₁ Tf
  rw [hc, Category.id_comp, ← hc] at T₂
  have hs : x ≫ sT = constPt x ≫ sT := by rw [← hu, ← Category.assoc, hx, Category.assoc]
  refine hT.hom_ext (hrep.inj _ _ _ _ tx ?_ Tf T₂) hs
  rw [Category.assoc, Category.assoc, hT.w, ← Category.assoc, hs, Category.assoc]
end GlobalTheory.SiegUnram
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
set_option maxHeartbeats 1000000
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)) (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TMap tT t f → TSieg bas bas' tT c → u ≫ pullback.snd _ _ = sT → SiegPB c Ag.univ (u ≫ pullback.fst _ _) → FormallyUnramified u ∧ LocallyQuasiFinite u := by
  first | exact @GlobalTheory.SiegUnram.formallyUnramified_and_locallyQuasiFinite | exact GlobalTheory.SiegUnram.formallyUnramified_and_locallyQuasiFinite | (intros; apply GlobalTheory.SiegUnram.formallyUnramified_and_locallyQuasiFinite <;> assumption)
