-- Prove2me | Definitions.hex_3f.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCompletionAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:54:59.762031+00:00
-- url     : https://prove2.me/theorems/3fbc881d-7a72-58c6-b6c5-8359d0ee27a7
-- title:
--   Is Completion At
-- statement:
--   Definitions and structural lemmas for Is Completion At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsCompletionAt.lean

import Mathlib
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRankOneIdem
import Definitions.hex_bb.hex_51.Def_Development_AbelianVarietyTheory_Statements_EllipticCurveLevels_RangeOnLieUnitEOne
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_e9.hex_3d.Thm_GlobalTheory_MoritaHT_unitE_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_VDiv_VarpiDivModule_muMod_hasOHeight
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField TensorProduct
namespace GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
section Corner
variable {Λ : Type} [Ring Λ] {Ow : Type} [CommRing Ow] {n : ℕ} [NeZero n] {T : Type} [CommRing T]
  [Algebra Ow T]
def IsWCorner (πw : Λ →+* Matrix (Fin n) (Fin n) Ow) (E : Λ) {G : PDivGroup p T}
    (ρ : PDivGroup.Action Λ G) (H : VarpiDivModule p Ow T) (iH : H.G ⟶ G) (rH : G ⟶ H.G) : Prop :=
  IsIdempotentElem E ∧ πw E = unitE Ow n ∧ (∀ x ∈ RingHom.ker πw, E * x = 0) ∧
    iH ≫ rH = 𝟙 H.G ∧ rH ≫ iH = (ρ E : G ⟶ G) ∧
    ∀ (a : Ow) (c : Λ), πw c = Matrix.scalar (Fin n) a →
      (H.ι a : H.G ⟶ H.G) = iH ≫ (ρ c : G ⟶ G) ≫ rH
end Corner
end GlobalTheory.UPel.HT.WPart
namespace GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime]
instance neZero_m (D : Datum p) : NeZero D.m := ⟨D.m_pos.ne'⟩
def IsCompletionAt {D : Datum p} {Ow : Type} [CommRing Ow] [IsLocalRing Ow] (b : Base D Ow) (i₀ : Fin D.a)
    (w : Ideal (𝓞 D.F)) : Prop :=
  ∀ k : ℕ, (maximalIdeal Ow ^ k).comap (b.t i₀) = w ^ k ∧
    Function.Surjective ((Ideal.Quotient.mk (maximalIdeal Ow ^ k)).comp (b.t i₀))
structure WProj (D : Datum p) {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] (b : Base D Ow) (i₀ : Fin D.a) where

  π : ℤ_[p] ⊗[ℤ] D.O →+* Matrix (Fin D.m) (Fin D.m) Ow

  surj : Function.Surjective π

  padic : ∀ c : ℤ_[p], π (c ⊗ₜ 1) = Matrix.scalar (Fin D.m) (algebraMap ℤ_[p] Ow c)

  scalar : ∀ c : 𝓞 D.F, π (1 ⊗ₜ algebraMap (𝓞 D.F) D.O c) = Matrix.scalar (Fin D.m) (b.t i₀ c)
variable {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow} {i₀ : Fin D.a}
structure WPartOf (πw : WProj D b i₀) {T : Type} [CommRing T] [Algebra Ow T] (A : Over (Sp T)) [GrpObj A]
    [IsCommMonObj A] (a : Out.RingAct A D.O) (H : VarpiDivModule p Ow T) where

  G : PDivGroup p T

  t : G.TorsionTower A

  E : ℤ_[p] ⊗[ℤ] D.O

  iH : H.G ⟶ G

  rH : G ⟶ H.G

  corner : IsWCorner πw.π E (t.ringAct a).padicExtend H iH rH
namespace WPartOf
variable {πw : WProj D b i₀} {T : Type} [CommRing T] [Algebra Ow T] {A : Over (Sp T)} [GrpObj A]
  [IsCommMonObj A] {a : Out.RingAct A D.O} {H : VarpiDivModule p Ow T}
end WPartOf
abbrev WPart (πw : WProj D b i₀) {T : Type} [CommRing T] [Algebra Ow T] {N : ℕ}
    (o : Obj b N (spMap (algebraMap Ow T))) (H : VarpiDivModule p Ow T) : Type 1 :=
  WPartOf πw o.A (htAct o) H
def IsWPart (πw : WProj D b i₀) {T : Type} [CommRing T] [Algebra Ow T] {N : ℕ}
    (o : Obj b N (spMap (algebraMap Ow T))) (H : VarpiDivModule p Ow T) : Prop :=
  Nonempty (WPart πw o H)
section Pull
variable {πw : WProj D b i₀} {T T' : Type} [CommRing T] [Algebra Ow T] [CommRing T'] [Algebra Ow T']
  {σ : T →+* T'}
def TowerInduced {G : PDivGroup p T} {G' : PDivGroup p T'} {A : Over (Sp T)} [GrpObj A] {A' : Over (Sp T')}
    [GrpObj A'] (t : G.TorsionTower A) (t' : G'.TorsionTower A') (φ : A'.left ⟶ A.left)
    (u : PDivGroup.SemiHom σ G' G) : Prop :=
  ∀ k, spMap (u.app k).toRingHom ≫ (t.y k).left = (t'.y k).left ≫ φ
variable {A : Over (Sp T)} [GrpObj A] [IsCommMonObj A] {A' : Over (Sp T')} [GrpObj A'] [IsCommMonObj A']
  {a : Out.RingAct A D.O} {a' : Out.RingAct A' D.O} {H : VarpiDivModule p Ow T} {H' : VarpiDivModule p Ow T'}
def IsInducedOf (w : WPartOf πw A a H) (w' : WPartOf πw A' a' H') (φ : A'.left ⟶ A.left)
    (s : PDivGroup.SemiHom σ H'.G H.G) : Prop :=
  ∃ u : PDivGroup.SemiHom σ w'.G w.G, TowerInduced w.t w'.t φ u ∧ s = cornerMap w'.iH w.rH u
end Pull
end GlobalTheory.UPel.HT.WPart
namespace GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT GlobalTheory.IwLevel GlobalTheory.DrinLev.HT IsLocalRing
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow}
  {i₀ : Fin D.a} {πw : WProj D b i₀} {N : ℕ}
section ObjPull
variable {T T' : Type} [CommRing T] [Algebra Ow T] [CommRing T'] [Algebra Ow T'] {σ : T →+* T'}
  {o : Obj b N (spMap (algebraMap Ow T))} {o' : Obj b N (spMap (algebraMap Ow T'))}
  {H : VarpiDivModule p Ow T} {H' : VarpiDivModule p Ow T'}
def IsInduced (w : WPart πw o H) (w' : WPart πw o' H') (m : ObjMap o' o (spMap σ))
    (s : PDivGroup.SemiHom σ H'.G H.G) : Prop :=
  IsInducedOf w w' m.φ s
end ObjPull
section Defo
variable {Or : Type} [CommRing Or] [IsLocalRing Or] [Algebra Ow Or]
  {Hb : VarpiDivModule p Ow (ResidueField Or)} {ox : Obj b N (spMap (algebraMap Ow (ResidueField Or)))}
def IsPointDefo (wx : WPart πw ox Hb) (A : LocAlg Ow Or) {oA : Obj b N (spMap (algebraMap Ow A.A))}
    (m : ObjMap ox oA (spMap A.red)) (Dd : Defo p Hb A.A A.red) : Prop :=
  ∃ wA : WPart πw oA Dd.H, IsInduced wA wx m Dd.s
end Defo
section Levels
variable {T : Type} [CommRing T] [Algebra Ow T] {o : Obj b N (spMap (algebraMap Ow T))}
  {H : VarpiDivModule p Ow T}
def IsCornerMod (πw : WProj D b i₀) (e : D.O) (ϖ : Ow) (k : ℕ) : Prop :=
  ∀ i j, πw.π (1 ⊗ₜ e) i j - unitE Ow D.m i j ∈ Ideal.span {ϖ ^ k}
def LevelMatch (w : WPart πw o H) {wI : Ideal (𝓞 D.F)} {k : ℕ} {e : D.O} {ϖ : Ow}
    (αh : HTLevel o wI k e) (αl : Level p H.G H.ι ϖ D.n k T) : Prop :=
  ∀ (x : Fin D.n → 𝓞 D.F) (y : Fin D.n → Ow), (∀ i, y i - b.t i₀ (x i) ∈ Ideal.span {ϖ ^ k}) →
    (αh.α fun i => Ideal.Quotient.mk _ (x i)).left =
      spMap ((αl.α fun i => Ideal.Quotient.mk _ (y i)).comp
        (w.iH.app k : w.G.A k →ₐ[T] H.G.A k)).toRingHom ≫ (w.t.y k).left
end Levels
end GlobalTheory.UPel.HT.WPart
namespace GlobalTheory.UPel.HT.WPart
open GlobalTheory.UPel.HT GlobalTheory.VDiv GlobalTheory.VDefo GlobalTheory.MoritaHT
section Basic₂
example (p : ℕ) [Fact p.Prime] :
    IsWCorner (Matrix.scalar (Fin 1) : ℤ_[p] →+* Matrix (Fin 1) (Fin 1) ℤ_[p]) 1
      (VarpiDivModule.muMod p).G.padicAction (VarpiDivModule.muMod p) (𝟙 _) (𝟙 _) := by
  refine ⟨IsIdempotentElem.one, by rw [map_one, unitE_one], fun x hx => ?_, Category.id_comp _, ?_,
    fun a c hc => ?_⟩
  · rw [_root_.one_mul]
    rw [RingHom.mem_ker] at hx
    exact (Matrix.scalar_inj).1 (hx.trans (map_zero _).symm)
  · rw [map_one, Category.id_comp]; rfl
  · obtain rfl := (Matrix.scalar_inj).1 hc.symm
    rw [Category.id_comp, Category.comp_id]
    rfl
example (p : ℕ) [Fact p.Prime] : (VarpiDivModule.muMod p).HasOHeight 1 ∧ ¬ (VarpiDivModule.muMod p).HasOHeight 0 :=
  ⟨VarpiDivModule.muMod_hasOHeight, fun h => one_ne_zero (h.2.2.trans (zero_mul _))⟩
example {p : ℕ} [Fact p.Prime] {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow}
    {i₀ : Fin D.a} (πw : WProj D b i₀) (e : D.O) (ϖ : Ow) : IsCornerMod πw e ϖ 0 := fun i j => by
  rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
example {p : ℕ} [Fact p.Prime] {D : Datum p} {Ow : Type} [CommRing Ow] [Algebra ℤ_[p] Ow] {b : Base D Ow}
    {i₀ : Fin D.a} (πw : WProj D b i₀) :
    πw.π 1 = 1 ∧ πw.π ((p : ℤ_[p]) ⊗ₜ 1) = Matrix.scalar (Fin D.m) (p : Ow) := by
  refine ⟨map_one _, ?_⟩
  rw [πw.padic, map_natCast]
end Basic₂
end GlobalTheory.UPel.HT.WPart


