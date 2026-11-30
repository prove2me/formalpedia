-- Prove2me | Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:03:58.547517+00:00
-- url     : https://prove2.me/theorems/cd186a3a-0edb-4670-8fa3-d3f8121b81ff
-- title:
--   Cup1 Coboundary Mem Boundaries
-- statement:
--   Definitions and structural lemmas for Cup1 Coboundary Mem Boundaries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Cup1CoboundaryMemBoundaries.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Theorems.hex_67.hex_1f.Thm_GlobalTheory_CechDR_IsPull1_zero
import Theorems.hex_1a.hex_79.Thm_GlobalTheory_CechDR_IsPull2_zero
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
namespace GlobalTheory.CompanionTheory.HopfC
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
abbrev dl {n : ℕ} (i : Fin (n + 1 + 1)) : Fin (n + 1) →o Fin (n + 1 + 1) := (Fin.succAboveOrderEmb i).toOrderHom
def fr (n : ℕ) : Fin (1 + 1) →o Fin (n + 1 + 1) := (Fin.castLEOrderEmb (by omega)).toOrderHom
def cst {n : ℕ} (m : ℕ) (i : Fin (n + 1)) : Fin (m + 1) →o Fin (n + 1) := ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩
def pr {n m : ℕ} (e : Fin (n + 1) →o Fin (m + 1)) : Cn F n →ₐ[R] Cn F m :=
  AlgHom.pi fun c ↦ (mp F (c.map (homOfLE (Fin.le_last (e (Fin.last n)))))).comp
    (Pi.evalAlgHom R (fun c : Fin (n + 1) ⥤ C ↦ (F.obj (c.obj (Fin.last n)))) (e.monotone.functor ⋙ c))
def cup1 (n : ℕ) : Cn F 1 →ₗ[R] Cn F n →ₗ[R] Cn F (n + 1) :=
  (LinearMap.mul R (Cn F (n + 1))).compl₁₂ (pr F (fr n)).toLinearMap (pr F (dl 0)).toLinearMap
def cup0 (n : ℕ) : Cn F 0 →ₗ[R] Cn F n →ₗ[R] Cn F n :=
  (LinearMap.mul R (Cn F n)).compl₁₂ (pr F (cst 0 0)).toLinearMap LinearMap.id
abbrev Bi (p q : ℕ) : Type :=
  ∀ (a : Fin (p + 1) ⥤ C) (b : Fin (q + 1) ⥤ C), F.obj (a.obj (Fin.last p)) ⊗[R] F.obj (b.obj (Fin.last q))
def bichain {N p q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1))
    (a : Fin (p + 1) ⥤ C) (b : Fin (q + 1) ⥤ C) : Fin (N + 1) ⥤ C × C :=
  (ρ₁.monotone.functor ⋙ a).prod' (ρ₂.monotone.functor ⋙ b)
def bv {N p q : ℕ} (ρ₁ : Fin (N + 1) →o Fin (p + 1)) (ρ₂ : Fin (N + 1) →o Fin (q + 1)) :
    Cn (box F) N →ₐ[R] Bi F p q :=
  AlgHom.pi fun a ↦ AlgHom.pi fun b ↦
    (Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (ρ₁ (Fin.last N))))))
      (mp F (b.map (homOfLE (Fin.le_last (ρ₂ (Fin.last N))))))).comp
      (Pi.evalAlgHom R (fun c : Fin (N + 1) ⥤ C × C ↦ ((box F).obj (c.obj (Fin.last N)))) (bichain ρ₁ ρ₂ a b))
variable {F}
theorem push_push {l : ℕ} (c : Fin (l + 1) ⥤ C) {i j k : Fin (l + 1)} (h₁ : i ≤ j) (h₂ : j ≤ k)
    (b : F.obj (c.obj i)) :
    mp F (c.map (homOfLE h₂)) (mp F (c.map (homOfLE h₁)) b) = mp F (c.map (homOfLE (h₁.trans h₂))) b := by
  rw [← mp_comp, ← c.map_comp]
  rfl
theorem pr_pr {n m l : ℕ} (e : Fin (n + 1) →o Fin (m + 1)) (e' : Fin (m + 1) →o Fin (l + 1)) (f : Cn F n) :
    pr F e' (pr F e f) = pr F (e'.comp e) f := by
  funext c
  exact push_push c _ _ _
theorem pr_congr {n m : ℕ} {e e' : Fin (n + 1) →o Fin (m + 1)} (h : ∀ i, e i = e' i) (f : Cn F n) :
    pr F e f = pr F e' f := by
  rw [show e = e' from OrderHom.ext _ _ (funext h)]
theorem dn_eq (n : ℕ) (f : Cn F n) : dn F n f = ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • pr F (dl i) f := by
  simp only [dn, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl
theorem cup1_apply (n : ℕ) (x : Cn F 1) (z : Cn F n) :
    cup1 F n x z = pr F (fr n) x * pr F (dl 0) z := rfl
theorem cup0_apply (n : ℕ) (β : Cn F 0) (z : Cn F n) :
    cup0 F n β z = pr F (cst 0 0) β * z := rfl
theorem val_dl {n : ℕ} (i : Fin (n + 1 + 1)) (t : Fin (n + 1)) :
    ((dl i t : Fin (n + 1 + 1)) : ℕ) = if t.1 < i.1 then t.1 else t.1 + 1 := by
  show ((Fin.succAbove i t : Fin (n + 1 + 1)) : ℕ) = _
  rw [Fin.succAbove]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · rfl
theorem val_fr (n : ℕ) (t : Fin (1 + 1)) : ((fr n t : Fin (n + 1 + 1)) : ℕ) = t.1 := rfl
theorem cst_apply {n : ℕ} (m : ℕ) (i : Fin (n + 1)) (t : Fin (m + 1)) : cst m i t = i := rfl
theorem coboundary_cup1 (n : ℕ) {x : Cn F 1} (hx : dn F 1 x = 0) (z : Cn F n) :
    dn F (n + 1) (cup1 F n x z) = -cup1 F (n + 1) x (dn F n z) := by
  let E : Fin 3 →o Fin (n + 3) := (Fin.castLEOrderEmb (by omega)).toOrderHom
  have hx' : pr F ((dl (0 : Fin (n + 3))).comp (fr n)) x - pr F ((dl (1 : Fin (n + 3))).comp (fr n)) x
      + pr F (fr (n + 1)) x = 0 := by
    have h0 := congrArg (pr F E) hx
    rw [dn_eq, Fin.sum_univ_three, map_zero] at h0
    simp only [map_add, map_smul, pr_pr] at h0
    have e0 : pr F (E.comp (dl 0)) x = pr F ((dl (0 : Fin (n + 3))).comp (fr n)) x := pr_congr (fun i ↦ by
      fin_cases i <;> rfl) x
    have e1 : pr F (E.comp (dl 1)) x = pr F ((dl (1 : Fin (n + 3))).comp (fr n)) x := pr_congr (fun i ↦ by
      fin_cases i <;> rfl) x
    have e2 : pr F (E.comp (dl 2)) x = pr F (fr (n + 1)) x := pr_congr (fun i ↦ by
      fin_cases i <;> rfl) x
    rw [e0, e1, e2] at h0
    simpa [sub_eq_add_neg] using h0
  rw [dn_eq (n + 1), dn_eq n, map_sum]
  simp only [map_smul, map_mul, cup1_apply, pr_pr]
  have e1 : pr F ((dl (1 : Fin (n + 3))).comp (dl 0)) z = pr F ((dl (0 : Fin (n + 3))).comp (dl 0)) z :=
    pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) z
  have e2 : ∀ j : Fin (n + 1), pr F ((dl j.succ.succ).comp (fr n)) x = pr F (fr (n + 1)) x := fun j ↦
    pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) x
  have e3 : ∀ j : Fin (n + 1), pr F ((dl j.succ.succ).comp (dl 0)) z = pr F ((dl 0).comp (dl j.succ)) z := fun j ↦
    pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) z
  have hs : ∑ j : Fin (n + 1), ((-1 : R) ^ (j.succ.succ : ℕ)) • (pr F ((dl j.succ.succ).comp (fr n)) x *
        pr F ((dl j.succ.succ).comp (dl 0)) z) =
      -∑ j : Fin (n + 1), ((-1 : R) ^ (j.succ : ℕ)) • (pr F (fr (n + 1)) x * pr F ((dl 0).comp (dl j.succ)) z) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [e2, e3]
    simp [pow_succ]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, hs, Fin.sum_univ_succ (n := n + 1)]
  simp only [e1, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, zero_add, pow_one, neg_smul, Fin.succ_zero_eq_one, Fin.val_one]
  linear_combination (pr F ((dl (0 : Fin (n + 3))).comp (dl 0)) z) * hx'
theorem coboundary_cup0 (n : ℕ) (β : Cn F 0) (z : Cn F n) :
    dn F n (cup0 F n β z) = cup1 F n (dn F 0 β) z + cup0 F (n + 1) β (dn F n z) := by
  have e1 : pr F (fr n) (dn F 0 β) = pr F ((dl (0 : Fin (n + 2))).comp (cst 0 0)) β - pr F (cst 0 0) β := by
    rw [dn_eq, Fin.sum_univ_two]
    simp only [map_add, map_smul, pr_pr, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_neg]
    rw [sub_eq_add_neg]
    congr 1
    · exact pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) β
    · congr 1
      exact pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) β
  have e2 : ∀ j : Fin (n + 1), pr F ((dl j.succ).comp (cst 0 0)) β = pr F (cst 0 0) β := fun j ↦
    pr_congr (fun i ↦ by ((apply Fin.ext; simp only [OrderHom.comp_coe, Function.comp_apply, val_dl, val_fr, cst_apply, Fin.val_succ, Fin.val_zero, Fin.val_one]; grind))) β
  rw [cup1_apply, e1, dn_eq n (cup0 F n β z), dn_eq n z, cup0_apply, cup0_apply]
  simp only [map_mul, pr_pr, map_smul, Finset.mul_sum, mul_smul_comm]
  rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [e2, Fin.val_zero, pow_zero, one_smul]
  ring
variable (F)
def Bd : ∀ n, Submodule R (Cn F n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (dn F n)
abbrev Zc (n : ℕ) : Submodule R (Cn F n) := LinearMap.ker (dn F n)
abbrev BZ (n : ℕ) : Submodule R (Zc F n) := (Bd F n).comap (Zc F n).subtype
def HH (n : ℕ) : Type := Zc F n ⧸ BZ F n
instance (n : ℕ) : AddCommGroup (HH F n) := inferInstanceAs (AddCommGroup (_ ⧸ BZ F n))
instance (n : ℕ) : Module R (HH F n) := inferInstanceAs (Module R (_ ⧸ BZ F n))
def HH.mk (n : ℕ) : Zc F n →ₗ[R] HH F n := Submodule.mkQ _
variable {F}
theorem HH.mk_eq_zero {n : ℕ} {z : Zc F n} : HH.mk F n z = 0 ↔ z.1 ∈ Bd F n :=
  Submodule.Quotient.mk_eq_zero _
theorem cup1_mem_cocycles (n : ℕ) (x : Zc F 1) (z : Zc F n) : cup1 F n x.1 z.1 ∈ Zc F (n + 1) := by
  have hz : dn F n z.1 = 0 := z.2
  rw [LinearMap.mem_ker, coboundary_cup1 n x.2, hz, map_zero, neg_zero]
theorem cup1_mem_boundaries (n : ℕ) (x : Zc F 1) (z : Cn F n) (hz : z ∈ Bd F n) : cup1 F n x.1 z ∈ Bd F (n + 1) := by
  cases n with
  | zero =>
    have : z = 0 := hz
    subst this
    simp
  | succ n =>
    obtain ⟨v, rfl⟩ := hz
    exact ⟨-cup1 F n x.1 v, by rw [map_neg, coboundary_cup1 n x.2, neg_neg]⟩
theorem cup1_coboundary_mem_boundaries (n : ℕ) (β : Cn F 0) (z : Zc F n) : cup1 F n (dn F 0 β) z.1 ∈ Bd F (n + 1) := by
  have hz : dn F n z.1 = 0 := z.2
  refine ⟨cup0 F n β z.1, ?_⟩
  rw [coboundary_cup0, hz, map_zero, add_zero]
variable (F)
def cz (n : ℕ) : Zc F 1 →ₗ[R] Zc F n →ₗ[R] Zc F (n + 1) :=
  LinearMap.mk₂ R (fun x z ↦ ⟨cup1 F n x.1 z.1, cup1_mem_cocycles n x z⟩)
    (fun x x' z ↦ Subtype.ext (by simp))
    (fun r x z ↦ Subtype.ext (by simp))
    (fun x z z' ↦ Subtype.ext (by simp))
    (fun r x z ↦ Subtype.ext (by simp))
theorem cz_val (n : ℕ) (x : Zc F 1) (z : Zc F n) : (cz F n x z).1 = cup1 F n x.1 z.1 := rfl
def Lc (n : ℕ) : HH F 1 →ₗ[R] HH F n →ₗ[R] HH F (n + 1) :=
  LinearMap.liftQ₂ (BZ F 1) (BZ F n) ((cz F n).compr₂ (HH.mk F (n + 1)))
    (by
      intro x hx
      obtain ⟨β, hβ⟩ : x.1 ∈ LinearMap.range (dn F 0) := hx
      refine LinearMap.mem_ker.2 (LinearMap.ext fun z ↦ ?_)
      refine HH.mk_eq_zero.2 ?_
      rw [cz_val, ← hβ]
      exact cup1_coboundary_mem_boundaries n β z)
    (by
      intro z hz
      refine LinearMap.mem_ker.2 (LinearMap.ext fun x ↦ ?_)
      exact HH.mk_eq_zero.2 (cup1_mem_boundaries n x z.1 hz))
section Pull
variable {F} {D : Type} [Category.{0} D] {G : D ⥤ CommAlgCat.{0} R}
theorem pulln_pr (m : CoefMap (RingHom.id R) F G) {n k : ℕ} (e : Fin (n + 1) →o Fin (k + 1)) (f : Cn F n) :
    pulln m k (pr F e f) = pr G e (pulln m n f) := by
  funext c
  exact m.naturality _ _
theorem pulln_dn (m : CoefMap (RingHom.id R) F G) (n : ℕ) (f : Cn F n) :
    pulln m (n + 1) (dn F n f) = dn G n (pulln m n f) := by
  rw [dn_eq, dn_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, pulln_pr]
theorem pulln_mem_Bd (m : CoefMap (RingHom.id R) F G) (n : ℕ) (z : Cn F n) (hz : z ∈ Bd F n) :
    pulln m n z ∈ Bd G n := by
  cases n with
  | zero =>
    have : z = 0 := hz
    subst this
    rw [map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨v, rfl⟩ := hz
    exact ⟨pulln m n v, (pulln_dn m n v).symm⟩
theorem pulln_mem_Zc (m : CoefMap (RingHom.id R) F G) (n : ℕ) (z : Zc F n) : pulln m n z.1 ∈ Zc G n := by
  have hz : dn F n z.1 = 0 := z.2
  rw [LinearMap.mem_ker, ← pulln_dn, hz, map_zero]
def pullZ (m : CoefMap (RingHom.id R) F G) (n : ℕ) : Zc F n →ₗ[R] Zc G n :=
  (pulln m n ∘ₗ (Zc F n).subtype).codRestrict (Zc G n) fun z ↦ pulln_mem_Zc m n z
def pullH (m : CoefMap (RingHom.id R) F G) (n : ℕ) : HH F n →ₗ[R] HH G n :=
  Submodule.mapQ (BZ F n) (BZ G n) (pullZ m n) fun z hz ↦ pulln_mem_Bd m n z.1 hz
end Pull
def prA {p p' q : ℕ} (e : Fin (p + 1) →o Fin (p' + 1)) : Bi F p q →ₐ[R] Bi F p' q :=
  AlgHom.pi fun a ↦ AlgHom.pi fun b ↦
    (Algebra.TensorProduct.map (mp F (a.map (homOfLE (Fin.le_last (e (Fin.last p)))))) (AlgHom.id R _)).comp
      ((Pi.evalAlgHom R (fun b : Fin (q + 1) ⥤ C ↦ (F.obj ((e.monotone.functor ⋙ a).obj (Fin.last p)) ⊗[R] F.obj (b.obj (Fin.last q)))) b).comp
        (Pi.evalAlgHom R (fun a : Fin (p + 1) ⥤ C ↦ ∀ b : Fin (q + 1) ⥤ C, F.obj (a.obj (Fin.last p)) ⊗[R] F.obj (b.obj (Fin.last q))) (e.monotone.functor ⋙ a)))
def prB {p q q' : ℕ} (e : Fin (q + 1) →o Fin (q' + 1)) : Bi F p q →ₐ[R] Bi F p q' :=
  AlgHom.pi fun a ↦ AlgHom.pi fun b ↦
    (Algebra.TensorProduct.map (AlgHom.id R _) (mp F (b.map (homOfLE (Fin.le_last (e (Fin.last q))))))).comp
      ((Pi.evalAlgHom R (fun b : Fin (q + 1) ⥤ C ↦ (F.obj (a.obj (Fin.last p)) ⊗[R] F.obj (b.obj (Fin.last q)))) (e.monotone.functor ⋙ b)).comp
        (Pi.evalAlgHom R (fun a : Fin (p + 1) ⥤ C ↦ ∀ b : Fin (q + 1) ⥤ C, F.obj (a.obj (Fin.last p)) ⊗[R] F.obj (b.obj (Fin.last q))) a))
variable {F}
variable (F)
def sI {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1 + 1) →o Fin (1 + 1) :=
  ⟨fun t ↦ if i.castSucc < t then 1 else 0, fun s t h ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.trans_le h) h₂
    · exact Fin.zero_le _
    · exact le_rfl⟩
def Sh (n : ℕ) : Cn (box F) (n + 1) →ₗ[R] Bi F 1 n :=
  ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ)) • (bv F (sI i) (Fin.predAboveOrderHom i)).toLinearMap
def S0 (n : ℕ) : Cn (box F) n →ₐ[R] Bi F 0 n := bv F (cst n 0) OrderHom.id
def con {I : Type} [Finite I] (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (M : Type)
    [AddCommGroup M] [Module R M] (Ξ : (∀ i, V i) →ₗ[R] R) : (∀ i, V i ⊗[R] M) →ₗ[R] M :=
  letI := Fintype.ofFinite I
  letI := Classical.decEq I
  (TensorProduct.lid R M).toLinearMap ∘ₗ LinearMap.rTensor M Ξ ∘ₗ (TensorProduct.piLeft R M V).symm.toLinearMap
def Con {p : ℕ} [Finite (Fin (p + 1) ⥤ C)] (Ξ : Cn F p →ₗ[R] R) (q : ℕ) : Bi F p q →ₗ[R] Cn F q :=
  LinearMap.pi fun b ↦ con (fun a : Fin (p + 1) ⥤ C ↦ F.obj (a.obj (Fin.last p))) (F.obj (b.obj (Fin.last q))) Ξ ∘ₗ
    LinearMap.pi fun a ↦ LinearMap.proj b ∘ₗ LinearMap.proj a
def TT [Finite (Fin (1 + 1) ⥤ C)] (Ξ : Cn F 1 →ₗ[R] R) (n : ℕ) : Cn (box F) (n + 1) →ₗ[R] Cn F n :=
  Con F Ξ n ∘ₗ Sh F n
def UU [Finite (Fin (0 + 1) ⥤ C)] (Θ : Cn F 0 →ₗ[R] R) (n : ℕ) : Cn (box F) n →ₗ[R] Cn F n :=
  Con F Θ n ∘ₗ (S0 F n).toLinearMap
def mulx (x : Cn F 1) : Cn F 0 →ₗ[R] Cn F 1 := LinearMap.mulLeft R x ∘ₗ (pr F (dl 0)).toLinearMap
def evF (T₀ : C) (ε : F.obj T₀ →ₐ[R] R) : Cn F 0 →ₗ[R] R :=
  ε.toLinearMap ∘ₗ LinearMap.proj (φ := fun c : Fin (0 + 1) ⥤ C ↦ (F.obj (c.obj (Fin.last 0)) : Type))
    ((Functor.const (Fin (0 + 1))).obj T₀)
def IsIdealValuedLiftSystemCocycle (u : H1 F →ₗ[R] HH F 1) : Prop :=
  ∀ (f : Z1 F) (x : Zc F 1), (∀ (T T' : C) (φ : T ⟶ T'), x.1 (ComposableArrows.mk₁ φ) = f.1 T T' φ) →
    u (H1.mk F f) = HH.mk F 1 x
def IsDegreeTwoComparison (u : H2 F →ₗ[R] HH F 2) : Prop :=
  ∀ (f : Z2 F) (x : Zc F 2), (∀ (T T' T'' : C) (φ : T ⟶ T') (ψ : T' ⟶ T''),
    x.1 (ComposableArrows.mk₂ φ ψ) = f.1 T T' T'' φ ψ) → u (H2.mk F f) = HH.mk F 2 x
end GlobalTheory.CompanionTheory.HopfC


