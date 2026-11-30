-- Prove2me | Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:42:17.890062+00:00
-- url     : https://prove2.me/theorems/def243d0-827b-5fd9-92bc-1a0e5857e161
-- title:
--   Second Cubical Law Iff Clause
-- statement:
--   Definitions and structural lemmas for Second Cubical Law Iff Clause, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/SecondCubicalLawIffClause.lean

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
namespace GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
section Gen
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
def genIso (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ)
    (w : LB.Gen (LB.LinComb L (K := K' ⊕ K) (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k))) :
    LB.Iso (LB.LinComb L φ ε) (LB.LinComb L φ' ε') where
  s := fun p => res (fun _ hy => Set.mem_iInter.2 fun k => by
      rcases k with k | k
      exacts [Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k] :
    LB.wchart L φ' p.1 ⊓ LB.wchart L φ p.2 ≤ LB.wchart L (Sum.elim φ' φ) (Sum.elim p.1 p.2)) (w.s (Sum.elim p.1 p.2))
theorem isoGen_genIso (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ)
    (w : LB.Gen (LB.LinComb L (K := K' ⊕ K) (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k))) :
    isoGen L φ ε φ' ε' (genIso φ ε φ' ε' w) = w := by
  have key : ∀ (j j' : K' ⊕ K → L.ι) (y : Y), j = j' →
      gm (𝟙 Y) y (LB.wchart L (Sum.elim φ' φ) j) (w.s j) = gm (𝟙 Y) y (LB.wchart L (Sum.elim φ' φ) j') (w.s j') := by
    rintro j _ y rfl; rfl
  refine congrArg LB.Gen.mk (funext fun j => unit_ext fun y hy => ?_)
  have h2 : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart L φ' (j ∘ Sum.inl) ⊓ LB.wchart L φ (j ∘ Sum.inr) :=
    ⟨Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (Sum.inl k), Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy (Sum.inr k)⟩
  exact (gm_res _ y _ hy _).trans ((gm_res _ y _ h2 _).trans (key _ _ y (Sum.elim_comp_inl_inr j)))
theorem genIso_isoGen (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ)
    (w : LB.Iso (LB.LinComb L φ ε) (LB.LinComb L φ' ε')) :
    genIso φ ε φ' ε' (isoGen L φ ε φ' ε' w) = w := by
  refine congrArg LB.Gen.mk (funext fun p => unit_ext fun y hy => ?_)
  have h2 : (𝟙 Y : Y ⟶ Y) y ∈ LB.wchart L (Sum.elim φ' φ) (Sum.elim p.1 p.2) := Set.mem_iInter.2 fun k => by
    rcases k with k | k
    exacts [Set.mem_iInter.1 hy.1 k, Set.mem_iInter.1 hy.2 k]
  exact (gm_res _ y _ hy _).trans (gm_res _ y _ h2 _)
def isoEquiv (φ : K → (Y ⟶ X)) (ε : K → ℤ) (φ' : K' → (Y ⟶ X)) (ε' : K' → ℤ) :
    LB.Iso (LB.LinComb L φ ε) (LB.LinComb L φ' ε') ≃
      LB.Gen (LB.LinComb L (K := K' ⊕ K) (Sum.elim φ' φ) (Sum.elim ε' fun k => -ε k)) :=
  ⟨isoGen L φ ε φ' ε', genIso φ ε φ' ε', genIso_isoGen φ ε φ' ε', isoGen_genIso φ ε φ' ε'⟩
end Gen
section Jets
variable {S : Type} [CommRing S] {d : ℕ}
end Jets
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}
def ptsOf (j : JetPts t.G x0 d) : ∀ m, jOG x0 d m 1 ⟶ t.G := fun m => jPt t.G x0 j 1 m 0
def ptsEquiv : JetPts t.G x0 d ≃ ∀ m, jOG x0 d m 1 ⟶ t.G where
  toFun := ptsOf t x0
  invFun := fun x m => homAt x0 (jetMap (fun p : Fin 1 × Fin d => X p.2) fun _ => X_mem_orig _) ≫ x m
  left_inv := fun j => funext fun m => by
    show homAt x0 _ ≫ homAt x0 _ ≫ j m = j m
    rw [← Category.assoc, homAt_comp]
    have : (jetMap (fun p : Fin 1 × Fin d => X p.2) fun _ => X_mem_orig _ :
        Jet S (Fin 1 × Fin d) m →ₐ[S] Jet S (Fin d) m).comp (jetIn (0 : Fin 1)) = AlgHom.id S _ :=
      jet_hom_ext fun s => by
        rw [AlgHom.comp_apply, jetIn, jetMap_mk, MvPolynomial.aeval_X, jetMap_mk, MvPolynomial.aeval_X]; rfl
    rw [this]
    exact (congrArg (· ≫ j m) (Over.OverMorphism.ext (Spec.map_id _) : homAt x0 (AlgHom.id S _) = 𝟙 _)).trans
      (Category.id_comp _)
  right_inv := fun x => funext fun m => by
    show homAt x0 _ ≫ homAt x0 _ ≫ x m = x m
    rw [← Category.assoc, homAt_comp]
    have : (jetIn (0 : Fin 1) : Jet S (Fin d) m →ₐ[S] _).comp
        (jetMap (fun p : Fin 1 × Fin d => X p.2) fun _ => X_mem_orig _) = AlgHom.id S _ :=
      jet_hom_ext fun s => by
        obtain ⟨k, s⟩ := s
        obtain rfl := Subsingleton.elim k 0
        rw [AlgHom.comp_apply, jetIn, jetMap_mk, MvPolynomial.aeval_X, jetMap_mk, MvPolynomial.aeval_X]; rfl
    rw [this]
    exact (congrArg (· ≫ x m) (Over.OverMorphism.ext (Spec.map_id _) : homAt x0 (AlgHom.id S _) = 𝟙 _)).trans
      (Category.id_comp _)
theorem jptG_ptsOf (j : JetPts t.G x0 d) {n : ℕ} (m : ℕ) (k : Fin n) :
    jptG t x0 d (ptsOf t x0 j) m k = jPt t.G x0 j n m k := by
  show homAt x0 _ ≫ homAt x0 _ ≫ j m = homAt x0 _ ≫ j m
  rw [← Category.assoc, homAt_comp]
  refine congrArg (fun g => homAt x0 g ≫ j m) (jet_hom_ext fun s => ?_)
  rw [AlgHom.comp_apply, jetIn, jetIn, jetCopy, jetMap_mk, MvPolynomial.aeval_X, jetMap_mk, MvPolynomial.aeval_X,
    jetMap_mk, MvPolynomial.aeval_X]
theorem pair_eq (j : JetPts t.G x0 d) (m : ℕ) : jPt t.G x0 j 2 m =
    ![jptG t x0 d (ptsOf t x0 j) m (0 : Fin 2), jptG t x0 d (ptsOf t x0 j) m (1 : Fin 2)] :=
  funext fun k => by fin_cases k <;> exact (jptG_ptsOf t x0 j m _).symm
def castGen {T : Over X0} {p q : Fin 2 → (T ⟶ t.G)} (h : p = q) :
    LB.Gen (cubeLB t.G p t.PP.L) ≃ LB.Gen (cubeLB t.G q t.PP.L) :=
  Equiv.cast (congrArg (fun p => LB.Gen (cubeLB t.G p t.PP.L)) h)
attribute [irreducible] castGen
def frEquiv (j : JetPts t.G x0 d) : FrameFam t.G x0 t.PP.L j ≃ ∀ m, FrTyG t x0 d (ptsOf t x0 j) m where
  toFun := fun e m => castGen t (pair_eq t x0 j m) (e m)
  invFun := fun e m => (castGen t (pair_eq t x0 j m)).symm (e m)
  left_inv := fun e => funext fun m => (castGen t (pair_eq t x0 j m)).symm_apply_apply (e m)
  right_inv := fun e => funext fun m => (castGen t (pair_eq t x0 j m)).apply_symm_apply (e m)
variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
section Clauses
variable (t x0 d) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (e' : ∀ m, FrTyG t x0 d x m)
def Ph1Clause (F : Fin d → PS S 2 d) (ph1 : PS S 3 d) : Prop :=
  ∀ m, ∃ u : (Jet S (Fin 3 × Fin d) m)ˣ, (u : Jet S (Fin 3 × Fin d) m) = psJet m ph1 ∧
    LB.Gen.Corr t.PP.L _ _ _ _
      (LB.pullGen t.PP.L (thφ t.G (x3 t.G)) thε t.cub.t
        (lift (jptG t x0 d x m (0 : Fin 3)) (lift (jptG t x0 d x m (1 : Fin 3)) (jptG t x0 d x m (2 : Fin 3)))).left)
      (scaleGenG t _ _ (unitΓ u) (LB.mulGen t.PP.L _ _ _ _
        (peG t x0 d x e' m ![fun j => psIn d m ![0, 1] (F j), fun j => X ((2 : Fin 3), j)])
        (LB.mulGen t.PP.L _ _ _ _
          (LB.invGen t.PP.L _ _ (peG t x0 d x e' m ![fun j => X ((0 : Fin 3), j), fun j => X ((2 : Fin 3), j)]))
          (LB.invGen t.PP.L _ _ (peG t x0 d x e' m ![fun j => X ((1 : Fin 3), j), fun j => X ((2 : Fin 3), j)])))))
def Ph2Clause (F : Fin d → PS S 2 d) (ph2 : PS S 3 d) : Prop :=
  ∀ m, ∃ u : (Jet S (Fin 3 × Fin d) m)ˣ, (u : Jet S (Fin 3 × Fin d) m) = psJet m ph2 ∧
    LB.Gen.Corr t.PP.L _ _ _ _
      (LB.pullGen t.PP.L (thφ t.G (x3 t.G)) thε t.cub.t
        (lift (jptG t x0 d x m (1 : Fin 3)) (lift (jptG t x0 d x m (2 : Fin 3)) (jptG t x0 d x m (0 : Fin 3)))).left)
      (scaleGenG t _ _ (unitΓ u) (LB.mulGen t.PP.L _ _ _ _
        (peG t x0 d x e' m ![fun j => X ((0 : Fin 3), j), fun j => psIn d m ![1, 2] (F j)])
        (LB.mulGen t.PP.L _ _ _ _
          (LB.invGen t.PP.L _ _ (peG t x0 d x e' m ![fun j => X ((0 : Fin 3), j), fun j => X ((1 : Fin 3), j)]))
          (LB.invGen t.PP.L _ _ (peG t x0 d x e' m ![fun j => X ((0 : Fin 3), j), fun j => X ((2 : Fin 3), j)])))))
def SyClause (sy : PS S 2 d) : Prop :=
  ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ, (u : Jet S (Fin 2 × Fin d) m) = psJet m sy ∧
    LB.Gen.Corr t.PP.L _ _ _ _ (e' m)
      (scaleGenG t _ _ (unitΓ u⁻¹) (peG t x0 d x e' m ![fun j => X ((1 : Fin 2), j), fun j => X ((0 : Fin 2), j)]))
abbrev AdTy (a : 𝓞 E) : Type :=
  LB.Gen (LB.LinComb t.PP.L
    (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
      (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]))
    (Sum.elim (cε 2) fun I => -cε 2 I))
def AdClause (act : 𝓞 E → Pt S 1 d) (a : 𝓞 E) (wL : AdTy t a) (ad : PS S 2 d) : Prop :=
  ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ, (u : Jet S (Fin 2 × Fin d) m) = psJet m ad ∧
    LB.Gen.Corr t.PP.L _ _ _ _
      (LB.mulGen t.PP.L _ _ _ _
        (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))).left)
        (peG t x0 d x e' m ![fun j => psIn d m ![0] (act a j), fun j => X ((1 : Fin 2), j)]))
      (scaleGenG t _ _ (unitΓ u)
        (peG t x0 d x e' m ![fun j => X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)]))
def AdRigid (a : 𝓞 E) (wL : AdTy t a) : Prop :=
  LB.Gen.Corr t.PP.L _ _ (Y := t.G.left) _ _
      (LB.pullGen t.PP.L _ _ wL (lift (𝟙 t.G) (1 : t.G ⟶ t.G)).left) (LB.oneGen t.PP.L) ∧
    LB.Gen.Corr t.PP.L _ _ (Y := t.G.left) _ _
      (LB.pullGen t.PP.L _ _ wL (lift (1 : t.G ⟶ t.G) (𝟙 t.G)).left) (LB.oneGen t.PP.L)
end Clauses
def adEquiv (a : 𝓞 E) : LB.Iso (cubeLB t.G ![fst t.G t.G ≫ t.act.act a, snd t.G t.G] t.PP.L)
    (cubeLB t.G ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)] t.PP.L) ≃ AdTy t a :=
  isoEquiv (L := t.PP.L) (lamφ t.G ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]) lamε
    (lamφ t.G ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)]) lamε
section Rigid
variable (t)
variable {t} {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {e' : ∀ m, FrTyG t x0 d x m} {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}
  (hz : ∀ m, homAt x0 (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) ≫ x m = 1)
include hz
end Rigid
end GlobalTheory.FrameCompare


