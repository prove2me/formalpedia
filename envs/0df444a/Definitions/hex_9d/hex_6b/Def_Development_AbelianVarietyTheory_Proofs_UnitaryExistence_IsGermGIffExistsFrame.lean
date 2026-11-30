-- Prove2me | Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:39:10.126404+00:00
-- url     : https://prove2.me/theorems/9d6b326a-433d-4e15-9f52-7aadf3a4f2ed
-- title:
--   Is Germ GIff Exists Frame
-- statement:
--   Definitions and structural lemmas for Is Germ GIff Exists Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/IsGermGIffExistsFrame.lean

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
section General
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
def genCast {φ φ' : K → (Y ⟶ X)} (ε : K → ℤ) (h : φ = φ') :
    LB.Gen (LB.LinComb L φ ε) ≃ LB.Gen (LB.LinComb L φ' ε) where
  toFun t := ⟨fun j => res (le_of_eq (congrArg (fun ψ => LB.wchart L ψ j) h.symm)) (t.s j)⟩
  invFun t := ⟨fun j => res (le_of_eq (congrArg (fun ψ => LB.wchart L ψ j) h)) (t.s j)⟩
  left_inv t := by
    subst h
    exact congrArg LB.Gen.mk (funext fun j => unit_ext fun y hy => (gm_res _ y _ hy _).trans (gm_res _ y _ hy _))
  right_inv t := by
    subst h
    exact congrArg LB.Gen.mk (funext fun j => unit_ext fun y hy => (gm_res _ y _ hy _).trans (gm_res _ y _ hy _))
theorem le_div (φ : K → (X ⟶ X)) (ε : K → ℤ) (j : Fin 1 ⊕ K → L.ι) :
    LB.wchart L (Sum.elim (fun _ : Fin 1 => 𝟙 X) φ) j ≤
      (LB.div (LB.LinComb L φ ε) L).U (j ∘ Sum.inr, j (Sum.inl 0)) := fun _ hy =>
  ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (Sum.inr k), Set.mem_iInter.1 hy (Sum.inl 0)⟩
theorem div_le (φ : K → (X ⟶ X)) (ε : K → ℤ) (p : (K → L.ι) × L.ι) :
    (LB.div (LB.LinComb L φ ε) L).U p ≤
      LB.wchart L (Sum.elim (fun _ : Fin 1 => 𝟙 X) φ) (Sum.elim (fun _ => p.2) p.1) := fun _ hy =>
  Set.mem_iInter.2 fun k => by
    rcases k with k | k
    · exact hy.2
    · exact Set.mem_iInter.1 hy.1 k
omit [Fintype K] in
theorem idx_split (j : Fin 1 ⊕ K → L.ι) : ∃ p : (K → L.ι) × L.ι, j = Sum.elim (fun _ => p.2) p.1 :=
  ⟨(j ∘ Sum.inr, j (Sum.inl 0)), funext fun k => by
    rcases k with k | k
    · rw [Subsingleton.elim k 0]; rfl
    · rfl⟩
def divEquiv (φ : K → (X ⟶ X)) (ε : K → ℤ) : LB.Iso L (LB.LinComb L φ ε) ≃
    LB.Gen (LB.LinComb L (Sum.elim (fun _ : Fin 1 => 𝟙 X) φ) (Sum.elim (fun _ => 1) fun k => -ε k)) where
  toFun w := ⟨fun j => res (le_div φ ε j) (w.s (j ∘ Sum.inr, j (Sum.inl 0)))⁻¹⟩
  invFun v := ⟨fun p => res (div_le φ ε p) (v.s (Sum.elim (fun _ => p.2) p.1))⁻¹⟩
  left_inv w := by
    obtain ⟨s⟩ := w
    refine congrArg LB.Gen.mk (funext fun p => unit_ext fun y hy => ?_)
    refine (gm_res _ y _ hy _).trans ((map_inv _ _).trans (inv_eq_iff_eq_inv.2 ?_))
    exact (gm_res _ y _ (div_le φ ε p hy) _).trans (map_inv _ _)
  right_inv v := by
    obtain ⟨s⟩ := v
    refine congrArg LB.Gen.mk (funext fun j => ?_)
    obtain ⟨p, rfl⟩ := idx_split j
    refine unit_ext fun y hy => ?_
    refine (gm_res _ y _ hy _).trans ((map_inv _ _).trans (inv_eq_iff_eq_inv.2 ?_))
    exact (gm_res _ y _ (le_div φ ε _ hy) _).trans (map_inv _ _)
end General
section Jets
variable {S : Type} [CommRing S] {d : ℕ}
def jetOut (m : ℕ) : Jet S (Fin 1 × Fin d) m →ₐ[S] Jet S (Fin d) m :=
  jetMap (fun p => MvPolynomial.X p.2) fun _ => X_mem_orig _
theorem jetOut_in (m : ℕ) : (jetOut m).comp (jetIn (0 : Fin 1)) = AlgHom.id S (Jet S (Fin d) m) := by
  apply jet_hom_ext
  intro i
  simp [jetOut, jetIn, jetMap_mk]
theorem jetIn_out (m : ℕ) : (jetIn (0 : Fin 1)).comp (jetOut m) = AlgHom.id S (Jet S (Fin 1 × Fin d) m) := by
  apply jet_hom_ext
  rintro ⟨i, j⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [jetOut, jetIn, jetMap_mk]
theorem jetCopy_in {n : ℕ} (m : ℕ) (i : Fin n) :
    (jetCopy (S := S) d m i).comp (jetIn (0 : Fin 1)) = jetIn i := by
  apply jet_hom_ext
  intro j
  simp [jetCopy, jetIn, jetMap_mk]
end Jets
section Compare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
def primEquiv : PrimIso t ≃ PrimTyG t := divEquiv (cφG t ![𝟙 t.G, t.act.act H.w0]) (cε 2)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
def chartEquiv : JetPts t.G x d ≃ ∀ m, jOG x d m 1 ⟶ t.G where
  toFun j m := jPt t.G x j 1 m 0
  invFun y m := homAt x (jetOut m) ≫ y m
  left_inv j := funext fun m => by
    show homAt x (jetOut m) ≫ homAt x (jetIn (0 : Fin 1)) ≫ j m = j m
    rw [← Category.assoc, homAt_comp, jetOut_in, homAt_id, Category.id_comp]
  right_inv y := funext fun m => by
    show homAt x (jetIn (0 : Fin 1)) ≫ homAt x (jetOut m) ≫ y m = y m
    rw [← Category.assoc, homAt_comp, jetIn_out, homAt_id, Category.id_comp]
theorem jptG_chartEquiv (j : JetPts t.G x d) {n : ℕ} (m : ℕ) (i : Fin n) :
    jptG t x d (chartEquiv t x j) m i = jPt t.G x j n m i := by
  show homAt x (jetCopy d m i) ≫ homAt x (jetIn (0 : Fin 1)) ≫ j m = homAt x (jetIn i) ≫ j m
  rw [← Category.assoc, homAt_comp, jetCopy_in]
theorem lamφ_eq (j : JetPts t.G x d) (m : ℕ) : lamφ t.G (jPt t.G x j 2 m) =
    cφG t ![jptG t x d (chartEquiv t x j) m (0 : Fin 2), jptG t x d (chartEquiv t x j) m (1 : Fin 2)] := by
  have h : jPt t.G x j 2 m =
      ![jptG t x d (chartEquiv t x j) m (0 : Fin 2), jptG t x d (chartEquiv t x j) m (1 : Fin 2)] := by
    funext i
    fin_cases i
    · exact (jptG_chartEquiv t x j m _).symm
    · exact (jptG_chartEquiv t x j m _).symm
  rw [h]
  rfl
def frameEquiv (j : JetPts t.G x d) :
    FrameFam t.G x t.PP.L j ≃ ∀ m, FrTyG t x d (chartEquiv t x j) m where
  toFun e m := genCast (L := t.PP.L) lamε (lamφ_eq t x j m) (e m)
  invFun e m := (genCast (L := t.PP.L) lamε (lamφ_eq t x j m)).symm (e m)
  left_inv e := funext fun m => (genCast (L := t.PP.L) lamε (lamφ_eq t x j m)).symm_apply_apply (e m)
  right_inv e := funext fun m => (genCast (L := t.PP.L) lamε (lamφ_eq t x j m)).apply_symm_apply (e m)
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)
end Compare
end GlobalTheory.GermSectionCompare


