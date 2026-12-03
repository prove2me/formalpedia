-- Prove2me | Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T08:10:13.975555+00:00
-- url     : https://prove2.me/theorems/3094ece1-2931-5d3f-a076-3692e3797a45
-- title:
--   Serre Class Of Cech Spectral Sequence
-- statement:
--   Definitions and structural lemmas for Serre Class Of Cech Spectral Sequence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Theorems.hex_e2.hex_5e.Thm_CrystallineSemistableComparison_Auxfb_zsm_cancel
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
namespace GlobalTheory.CompanionTheory.CechSerre
section Abstract
variable {R : Type} [CommRing R]
def colMap (K : DCx.{w} R) (p : ℕ) : Cx.Hom (K.col p) (K.col (p + 1)) (RingHom.id R) :=
  ⟨fun q => K.dh p q, fun q x => (K.hv p q x).symm⟩
def colH (K : DCx.{w} R) (q : ℕ) : Cx.{w} R where
  X p := (K.col p).H q
  d p := (colMap K p).mapH q
  dd p x := by
    obtain ⟨a, ha, rfl⟩ := (P.cls_surj (K.col p) q).1 x
    have h1 : (K.col (p + 1)).d q ((colMap K p).f q a) = 0 := by
      rw [(colMap K p).comm, ha, map_zero]
    have h2 : (K.col (p + 2)).d q ((colMap K (p + 1)).f q ((colMap K p).f q a)) = 0 := by
      rw [(colMap K (p + 1)).comm, h1, map_zero]
    rw [P.mapH_cls _ q a ha h1, P.mapH_cls _ q _ h1 h2, (P.cls_surj (K.col (p + 2)) q).2.1]
    have h3 : (colMap K (p + 1)).f q ((colMap K p).f q a) = 0 := K.hh p q a
    rw [h3]
    exact Submodule.zero_mem _
end Abstract
section Nerve
variable {C : Type u} [Category.{v} C] {ι : Type}
def idxF (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) : C ⥤ Type where
  obj T := {α // U α T}
  map φ := TypeCat.ofHom fun a => ⟨a.1, hU a.1 φ a.2⟩
def idxπ (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) : idxF U hU ⟶ (Functor.const C).obj PUnit where
  app T := TypeCat.ofHom fun _ => PUnit.unit
def tupF (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) {p : ℕ} (i : Fin (p + 1) → ι) :
    (capT U i).FullSubcategory ⥤ (CH.cech (idxπ U hU) p).Elements where
  obj T := ⟨T.obj, ⟨fun k => ⟨i k, T.property k⟩, fun _ _ => rfl⟩⟩
  map φ := ⟨φ.hom, Subtype.ext (funext fun k => Subtype.ext rfl)⟩
variable {R : Type} [CommRing R]
def tupM (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) {p : ℕ} (i : Fin (p + 1) → ι) :
    CH.Mor (CH.elF (CH.cech (idxπ U hU) p) F) ((capT U i).ι ⋙ F) (RingHom.id R) where
  G := tupF U hU i
  τ _ := LinearMap.id
  nat _ _ := rfl
abbrev dbl (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) : DCx.{max u v w} R :=
  (CH.cechCos (idxπ U hU) F).dcx
end Nerve
section Serre
variable {R : Type} [CommRing R] (𝒮 : Serre.{w} R)
end Serre
section Filt
variable {R : Type} [CommRing R] (K : DCx.{w} R) (n : ℕ)
def Zf (a : ℕ) : Submodule R (K.tot.Z n) where
  carrier := {z | ∀ p q, p < a → z.1.1 p q = 0}
  add_mem' {x y} hx hy p q h := by
    change x.1.1 p q + y.1.1 p q = 0
    rw [hx p q h, hy p q h, add_zero]
  zero_mem' p q h := rfl
  smul_mem' c x hx p q h := by
    change c • x.1.1 p q = 0
    rw [hx p q h, smul_zero]
def clsZ (a : ℕ) : Zf K n a →ₗ[R] K.tot.H n :=
  (Submodule.mkQ _).comp (Zf K n a).subtype
def Ff (a : ℕ) : Submodule R (K.tot.H n) := LinearMap.range (clsZ K n a)
end Filt
section Pieces
theorem mapH_sum {R : Type} [CommRing R] {A B : Cx.{w} R} {κ : Type} [Fintype κ] (ψ : Cx.Hom A B (RingHom.id R))
    (φ : κ → Cx.Hom A B (RingHom.id R)) (c : κ → ℤ) (q : ℕ)
    (h : ∀ x, ψ.f q x = ∑ k, c k • (φ k).f q x) (x : A.H q) :
    ψ.mapH q x = ∑ k, c k • (φ k).mapH q x := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  have e : ψ.mapZ q z = ∑ k, c k • (φ k).mapZ q z := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h z.1
  change Submodule.mkQ _ (ψ.mapZ q z) = ∑ k, c k • Submodule.mkQ _ ((φ k).mapZ q z)
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_zsmul _ _ _
theorem col_comm : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type} (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) (p q : ℕ) (x : ((dbl U hU F).col p).H q), (cechH F U q).d p (fun i => (tupM U hU F i).pull q x) = fun i => (tupM U hU F i).pull q ((colMap (dbl U hU F) p).mapH q x) := by
  intro R _ C _ ι U hU F p q x
  funext i
  have h1 := mapH_sum (colMap (dbl U hU F) p)
    (fun k : Fin (p + 2) => (CH.elMor (CH.cechMap (idxπ U hU) k.succAbove) F).hom) (fun k => (-1 : ℤ) ^ (k : ℕ)) q
    (fun a => Cos.d_apply ((CH.cechCos (idxπ U hU) F).cos q) p a) x
  rw [h1, map_sum, Cos.d_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul]
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  rfl
end Pieces
section Nerve2
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type}
  (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) {p q : ℕ}
def tupI (s : ComposableArrows (CH.cech (idxπ U hU) p).Elements q) : Fin (p + 1) → ι :=
  fun a => ((s.obj 0).2.1 a).1
def tupL (s : ComposableArrows (CH.cech (idxπ U hU) p).Elements q) :
    ComposableArrows (capT U (tupI U hU s)).FullSubcategory q :=
  (capT U (tupI U hU s)).lift (s ⋙ CategoryOfElements.π _) fun k a =>
    hU _ (s.map (homOfLE (Fin.zero_le k))).1 ((s.obj 0).2.1 a).2
end Nerve2
section Lead
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}
theorem dv_lead (x : ∀ p q, K.X p q) (hD : K.D x = 0) (a q : ℕ) (h0 : ∀ p q, p < a → x p q = 0) :
    K.dv a q (x a q) = 0 := by
  have h1 := congrFun (congrFun hD a) (q + 1)
  rw [DCx.D_apply] at h1
  have h2 : K.Dh x a (q + 1) = 0 := by
    cases a with
    | zero => rfl
    | succ a =>
      show K.dh a (q + 1) (x a (q + 1)) = 0
      rw [h0 a _ (by omega), map_zero]
  rw [h2, zero_add] at h1
  exact Auxfb.zsm_cancel a _ h1
theorem dh_lead (x : ∀ p q, K.X p q) (hD : K.D x = 0) (a q : ℕ) : K.dh a q (x a q) ∈ (K.col (a + 1)).B q := by
  have h1 := congrFun (congrFun hD (a + 1)) q
  rw [DCx.D_apply] at h1
  cases q with
  | zero =>
    show _ ∈ (⊥ : Submodule R _)
    rw [Submodule.mem_bot]
    simpa [DCx.Dh, DCx.Dv] using h1
  | succ q =>
    refine ⟨-((-1 : ℤ) ^ (a + 1) • x (a + 1) q), ?_⟩
    show K.dv (a + 1) q _ = _
    rw [map_neg, map_zsmul]
    exact (eq_neg_of_add_eq_zero_left h1).symm
theorem D_zero (z : K.tot.Z n) : K.D z.1.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 z.2)
def lead (a q : ℕ) : Zf K n a →ₗ[R] K.X a q where
  toFun z := z.1.1.1 a q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def leadC (a q : ℕ) : Zf K n a →ₗ[R] (K.col a).H q :=
  (Submodule.mkQ _).comp ((lead K a q).codRestrict ((K.col a).Z q) fun z =>
    dv_lead K z.1.1.1 (D_zero K z.1) a q z.2)
theorem leadC_eq (a q : ℕ) (z : Zf K n a) (h) : leadC K a q z = (K.col a).cls (z.1.1.1 a q) h := rfl
theorem leadC_mem (a q : ℕ) (z : Zf K n a) : leadC K a q z ∈ (colH K q).Z a := by
  have hv : (K.col a).d q (z.1.1.1 a q) = 0 := dv_lead K z.1.1.1 (D_zero K z.1) a q z.2
  have hb : (K.col (a + 1)).d q ((colMap K a).f q (z.1.1.1 a q)) = 0 := by
    rw [(colMap K a).comm, hv, map_zero]
  change (colMap K a).mapH q (leadC K a q z) = 0
  rw [leadC_eq K a q z hv, P.mapH_cls _ q _ hv hb, (P.cls_surj _ q).2.1]
  exact dh_lead K z.1.1.1 (D_zero K z.1) a q
def leadE (a q : ℕ) : Zf K n a →ₗ[R] (colH K q).H a :=
  (Submodule.mkQ _).comp ((leadC K a q).codRestrict ((colH K q).Z a) (leadC_mem K a q))
end Lead
section Main
variable {R : Type} [CommRing R]
variable {C : Type u} [Category.{v} C] {ι : Type}
def colCmp (U : ι → ObjectProperty C) (hU : ∀ α, Cosieve (U α)) (F : C ⥤ ModuleCat.{w} R) (q : ℕ) :
    Cx.Hom (colH (dbl U hU F) q) (cechH F U q).cx (RingHom.id R) where
  f p := LinearMap.pi fun i => (tupM U hU F i).pull q
  comm p x := col_comm U hU F p q x
end Main
end GlobalTheory.CompanionTheory.CechSerre


