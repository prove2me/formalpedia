-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.operations_alt_qi
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:12:49.920344+00:00
-- url     : https://prove2.me/submissions/be7e3e1e-4d55-4a85-b5a5-c19f655866fd

import Definitions.hex_0b.hex_7e.Def_HodgeComputerFormal_CechDeRham_OperationsAlt

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section AlternatingCechProof

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

private def cechAltPureComplex (U : FinAffineCover X) (p : ℕ) : KComplex.{u, u} K :=
  KComplex.ofNat (fun q => cechAltSubmodule sX U.open_ p q)
    (fun q => (cechAltBicomplex sX U).dV p q)
    (fun q => (cechAltBicomplex sX U).dV_dV p q)

private def cechAltPureIncl (U : FinAffineCover X) (p : ℕ) :
    KChainMap (cechAltPureComplex sX U p) (cechCohomComplex sX U.open_ p) where
  f := fun n => match n with
    | Int.ofNat q => (cechAltSubmodule sX U.open_ p q).subtype
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat _ => LinearMap.ext fun _ => rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private def cechAltPureRetract (U : FinAffineCover X) (p : ℕ) :
    KChainMap (cechCohomComplex sX U.open_ p) (cechAltPureComplex sX U p) where
  f := fun n => match n with
    | Int.ofNat q =>
      { toFun := fun c => ⟨cechAltProj sX U.open_ p q c, cechAltProj_isAlt sX U.open_ p q c⟩
        map_add' := fun _ _ => Subtype.ext (map_add (cechAltProj sX U.open_ p q) _ _)
        map_smul' := fun r c => Subtype.ext (map_smul (cechAltProj sX U.open_ p q) r c) }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat q => LinearMap.ext fun c => Subtype.ext
        (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) c).symm
    | Int.negSucc 0 => LinearMap.ext fun _ => Subtype.ext (by
        change (0 : cechObj sX U.open_ p 0) = cechAltProj sX U.open_ p 0 0; exact (map_zero _).symm)
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private lemma cechAltPureRetract_comp_incl (U : FinAffineCover X) (p : ℕ) :
    (cechAltPureRetract sX U p).comp (cechAltPureIncl sX U p) =
      KChainMap.id (cechAltPureComplex sX U p) := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat q =>
    refine LinearMap.ext fun c => Subtype.ext ?_
    exact cechAltProj_of_isAlt sX U.open_ p q c.1 c.2

/-- Antisymmetrization along the first (`α`) index on `pureDoubleCechObj sX U.open_ U.open_ p a b`. -/
private def pureDoubleAltProj (U : FinAffineCover X) (p a b : ℕ) :
    pureDoubleCechObj sX U.open_ U.open_ p a b →ₗ[K] pureDoubleCechObj sX U.open_ U.open_ p a b where
  toFun c α β :=
    (((a + 1).factorial : K)⁻¹) •
      ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c (α ∘ σ) β)
  map_add' c₁ c₂ := by
    funext α β
    change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c₁ (α ∘ σ) β + c₂ (α ∘ σ) β) =
      (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c₁ (α ∘ σ) β) +
      (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c₂ (α ∘ σ) β)
    simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
  map_smul' r c := by
    funext α β
    change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (r • c (α ∘ σ) β) =
      r • ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c (α ∘ σ) β))
    rw [smul_comm r (((a + 1).factorial : K)⁻¹)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, smul_comm]

omit [CharZero K] in
private lemma pureDoubleAltProj_eq_row (U : FinAffineCover X) (p a b : ℕ)
    (c : pureDoubleCechObj sX U.open_ U.open_ p a b)
    (α : Fin (a + 1) → Fin U.m) (β : Fin (b + 1) → Fin U.m) :
    deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        (pureDoubleAltProj sX U p a b c α β) =
      cechAltProj sX (fun i => U.open_ i ⊓ U.inter β) p a
        (fun α' => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p
          (c α' β)) α := by
  change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
      ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p (c (α ∘ σ) β)) =
    (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => U.open_ i ⊓ U.inter β) α σ).symm) p
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ σ))) p
          (c (α ∘ σ) β))
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => by
    rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

private lemma pureDoubleAltProj_comm_dH (U : FinAffineCover X) (p a b : ℕ)
    (c : pureDoubleCechObj sX U.open_ U.open_ p a b) :
    pureDoubleAltProj sX U p (a + 1) b (pureDoubleCechDH sX U.open_ U.open_ p a b c) =
      pureDoubleCechDH sX U.open_ U.open_ p a b (pureDoubleAltProj sX U p a b c) := by
  funext α β
  let rowFam : Fin U.m → X.Opens := fun i => U.open_ i ⊓ U.inter β
  let cβ : cechObj sX rowFam p a := fun α' =>
    deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p (c α' β)
  have hcomm := congrFun (LinearMap.congr_fun (cechAltProj_comm_cechDiff sX rowFam p a) cβ) α
  have htr := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p) hcomm
  have hL : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
      (cechAltProj sX rowFam p (a + 1) (cechDiff sX rowFam p a cβ) α) =
      pureDoubleAltProj sX U p (a + 1) b (pureDoubleCechDH sX U.open_ U.open_ p a b c) α β := by
    have hdh : cechDiff sX rowFam p a cβ = fun α' =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p
          (pureDoubleCechDH sX U.open_ U.open_ p a b c α' β) := by
      funext α'
      change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face rowFam α' i) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α' ∘ i.succAbove))) p
            (c (α' ∘ i.succAbove) β)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α' i)) p
              (c (α' ∘ i.succAbove) β))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    rw [hdh, ← pureDoubleAltProj_eq_row, deRhamSecRes_comp_apply, deRhamSecRes_id,
        LinearMap.id_apply]
  have hR : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
      (cechDiff sX rowFam p a (cechAltProj sX rowFam p a cβ) α) =
      pureDoubleCechDH sX U.open_ U.open_ p a b (pureDoubleAltProj sX U p a b c) α β := by
    have halt : cechAltProj sX rowFam p a cβ = fun α' =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p
          (pureDoubleAltProj sX U p a b c α' β) := by
      funext α'; exact (pureDoubleAltProj_eq_row sX U p a b c α' β).symm
    rw [halt]
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 • deRhamSecRes sX (opensInter_le_face rowFam α i) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ i.succAbove))) p
            (pureDoubleAltProj sX U p a b c (α ∘ i.succAbove) β))) =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
          (pureDoubleAltProj sX U p a b c (α ∘ i.succAbove) β)
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  exact hL.symm.trans (htr.trans hR)

omit [CharZero K] in
private lemma pureDoubleAltProj_comm_dV (U : FinAffineCover X) (p a b : ℕ)
    (c : pureDoubleCechObj sX U.open_ U.open_ p a b) :
    pureDoubleAltProj sX U p a (b + 1) (pureDoubleCechDV sX U.open_ U.open_ p a b c) =
      pureDoubleCechDV sX U.open_ U.open_ p a b (pureDoubleAltProj sX U p a b c) := by
  funext α β
  change (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
      deRhamSecRes sX (inf_le_inf_right (U.inter β)
        (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ σ)) (opensInter_le_face U.open_ β j)) p
            (c (α ∘ σ) (β ∘ j.succAbove))) =
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
        ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (inf_le_inf_right (U.inter (β ∘ j.succAbove))
            (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p
              (c (α ∘ σ) (β ∘ j.succAbove)))
  have hLHS : ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β)
          (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)) p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter (α ∘ σ)) (opensInter_le_face U.open_ β j)) p
              (c (α ∘ σ) (β ∘ j.succAbove))) =
      ∑ σ : Equiv.Perm (Fin (a + 1)), ∑ j : Fin (b + 2),
        (Equiv.Perm.sign σ : ℤ) • (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX ((inf_le_inf_right (U.inter β)
            (le_of_eq (opensInter_comp_perm U.open_ α σ).symm)).trans
              (inf_le_inf_left (U.inter (α ∘ σ)) (opensInter_le_face U.open_ β j))) p
            (c (α ∘ σ) (β ∘ j.succAbove)) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, deRhamSecRes_comp_apply]
  rw [hLHS, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_comm ((-1 : ℤ) ^ j.1) (((a + 1).factorial : K)⁻¹)]
  congr 1
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => by
    rw [map_zsmul, deRhamSecRes_comp_apply, smul_comm ((-1 : ℤ) ^ j.1)]

omit [CharZero K] in
private lemma altDoubleSubmodule_zero (U : FinAffineCover X) (p a b : ℕ)
    (β : Fin (b + 1) → Fin U.m) :
    IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α : Fin (a + 1) → Fin U.m =>
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
          ((0 : pureDoubleCechObj sX U.open_ U.open_ p a b) α β)) :=
  ⟨fun _ _ => map_zero _, fun α σ => by
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ σ))) p 0 =
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => U.open_ i ⊓ U.inter β) α σ)) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p 0)
    simp only [map_zero, smul_zero]⟩

omit [CharZero K] in
private lemma altDoubleSubmodule_add (U : FinAffineCover X) (p a b : ℕ)
    {c₁ c₂ : pureDoubleCechObj sX U.open_ U.open_ p a b}
    (h₁ : ∀ β, IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p (c₁ α β)))
    (h₂ : ∀ β, IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p (c₂ α β)))
    (β : Fin (b + 1) → Fin U.m) :
    IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        ((c₁ + c₂) α β)) :=
  ⟨fun α hni => by
    have ha₁ := (h₁ β).1 α hni; dsimp only at ha₁
    have ha₂ := (h₂ β).1 α hni; dsimp only at ha₂
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
      (c₁ α β + c₂ α β) = 0
    rw [map_add, ha₁, ha₂, add_zero],
   fun α σ => by
    have ha₁ := (h₁ β).2 α σ; dsimp only at ha₁
    have ha₂ := (h₂ β).2 α σ; dsimp only at ha₂
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ σ))) p
        (c₁ (α ∘ σ) β + c₂ (α ∘ σ) β) =
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => U.open_ i ⊓ U.inter β) α σ)) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
            (c₁ α β + c₂ α β))
    rw [map_add, map_add, map_add, smul_add, ha₁, ha₂]⟩

omit [CharZero K] in
private lemma altDoubleSubmodule_smul (U : FinAffineCover X) (p a b : ℕ)
    (r : K) {c : pureDoubleCechObj sX U.open_ U.open_ p a b}
    (hc : ∀ β, IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p (c α β)))
    (β : Fin (b + 1) → Fin U.m) :
    IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
      (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        ((r • c) α β)) :=
  ⟨fun α hni => by
    have ha := (hc β).1 α hni; dsimp only at ha
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
      (r • c α β) = 0
    rw [map_smul, ha, smul_zero],
   fun α σ => by
    have ha := (hc β).2 α σ; dsimp only at ha
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ σ))) p
        (r • c (α ∘ σ) β) =
      (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => U.open_ i ⊓ U.inter β) α σ)) p
          (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
            (r • c α β))
    rw [map_smul, map_smul, map_smul, ha, smul_comm]⟩

private def altDoubleSubmodule (U : FinAffineCover X) (p a b : ℕ) :
    Submodule K (pureDoubleCechObj sX U.open_ U.open_ p a b) where
  carrier := {c | ∀ β, IsAltCech sX (fun i => U.open_ i ⊓ U.inter β)
    (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
      (c α β))}
  zero_mem' := altDoubleSubmodule_zero sX U p a b
  add_mem' h₁ h₂ := altDoubleSubmodule_add sX U p a b h₁ h₂
  smul_mem' r _ hc := altDoubleSubmodule_smul sX U p a b r hc

private lemma pureDoubleAltProj_mem (U : FinAffineCover X) (p a b : ℕ)
    (c : pureDoubleCechObj sX U.open_ U.open_ p a b) :
    pureDoubleAltProj sX U p a b c ∈ altDoubleSubmodule sX U p a b := by
  intro β
  have heq : (fun α => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
      (pureDoubleAltProj sX U p a b c α β)) =
      cechAltProj sX (fun i => U.open_ i ⊓ U.inter β) p a
        (fun α' => deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α')) p
          (c α' β)) := funext fun α => pureDoubleAltProj_eq_row sX U p a b c α β
  rw [heq]
  exact cechAltProj_isAlt sX _ p a _

private lemma pureDoubleAltProj_of_mem (U : FinAffineCover X) (p a b : ℕ)
    {c : pureDoubleCechObj sX U.open_ U.open_ p a b}
    (hc : c ∈ altDoubleSubmodule sX U p a b) :
    pureDoubleAltProj sX U p a b c = c := by
  funext α β
  have h1 := pureDoubleAltProj_eq_row sX U p a b c α β
  rw [cechAltProj_of_isAlt sX _ p a _ (hc β)] at h1
  have h2 := congrArg
    (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p) h1
  simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using h2

/-- Sub-bicomplex of `pureDoubleCech U U p` alternating in the first (`α`) index. -/
private def altDoubleCech (U : FinAffineCover X) (p : ℕ) : KBicomplex.{u, u} K where
  obj a b := altDoubleSubmodule sX U p a b
  dH a b :=
    ((pureDoubleCechDH sX U.open_ U.open_ p a b).comp
      (altDoubleSubmodule sX U p a b).subtype).codRestrict
      (altDoubleSubmodule sX U p (a + 1) b) fun c => by
        change pureDoubleCechDH sX U.open_ U.open_ p a b c.1 ∈ _
        rw [← pureDoubleAltProj_of_mem sX U p a b c.2, ← pureDoubleAltProj_comm_dH]
        exact pureDoubleAltProj_mem sX U p (a + 1) b _
  dV a b :=
    ((pureDoubleCechDV sX U.open_ U.open_ p a b).comp
      (altDoubleSubmodule sX U p a b).subtype).codRestrict
      (altDoubleSubmodule sX U p a (b + 1)) fun c => by
        change pureDoubleCechDV sX U.open_ U.open_ p a b c.1 ∈ _
        rw [← pureDoubleAltProj_of_mem sX U p a b c.2, ← pureDoubleAltProj_comm_dV]
        exact pureDoubleAltProj_mem sX U p a (b + 1) _
  dH_dH a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX U.open_ U.open_ p).dH_dH a b) c.1)
  dV_dV a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX U.open_ U.open_ p).dV_dV a b) c.1)
  comm a b := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((pureDoubleCech sX U.open_ U.open_ p).comm a b) c.1)

private lemma augToTot_comp_map {K' : Type u} [CommRing K']
    (B₁ B₂ : KBicomplex.{u, u} K')
    (ιB : ∀ a b, B₁.obj a b →ₗ[K'] B₂.obj a b)
    (A₁ A₂ : ℕ → Type u)
    [∀ a, AddCommGroup (A₁ a)] [∀ a, Module K' (A₁ a)]
    [∀ a, AddCommGroup (A₂ a)] [∀ a, Module K' (A₂ a)]
    (dA₁ : ∀ a, A₁ a →ₗ[K'] A₁ (a + 1)) (hdA₁ : ∀ a, (dA₁ (a + 1)).comp (dA₁ a) = 0)
    (dA₂ : ∀ a, A₂ a →ₗ[K'] A₂ (a + 1)) (hdA₂ : ∀ a, (dA₂ (a + 1)).comp (dA₂ a) = 0)
    (ε₁ : ∀ a, A₁ a →ₗ[K'] B₁.obj a 0) (hεH₁ : _) (hεV₁ : _)
    (ε₂ : ∀ a, A₂ a →ₗ[K'] B₂.obj a 0) (hεH₂ : _) (hεV₂ : _)
    (φB : KChainMap B₁.tot B₂.tot)
    (hφB : ∀ m x a b h, φB.f (Int.ofNat m) x a b h = ιB a b (x a b h))
    (φA : KChainMap (KComplex.ofNat A₁ dA₁ hdA₁) (KComplex.ofNat A₂ dA₂ hdA₂))
    (hε : ∀ a x, ιB a 0 (ε₁ a x) = ε₂ a (φA.f (Int.ofNat a) x)) :
    φB.comp (B₁.augToTot A₁ dA₁ hdA₁ ε₁ hεH₁ hεV₁) =
      (B₂.augToTot A₂ dA₂ hdA₂ ε₂ hεH₂ hεV₂).comp φA := by
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun a => ?_
    funext p₀ q₀ h
    change φB.f (Int.ofNat m) ((B₁.augToTot A₁ dA₁ hdA₁ ε₁ hεH₁ hεV₁).f (Int.ofNat m) a) p₀ q₀ h = _
    rw [hφB]
    cases q₀ with
    | zero =>
      have hp : m = p₀ := by have := h.down; omega
      subst hp
      exact hε m a
    | succ q' =>
      exact map_zero (ιB p₀ (q' + 1))

private lemma isQuasiIso_of_comp_eq {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hf : f.IsQuasiIso) (hh : h.IsQuasiIso) : g.IsQuasiIso := fun n => by
  have hlin : (g.mapH n).comp (f.mapH n) = h.mapH n :=
    (KChainMap.mapH_comp g f n).symm.trans (congrArg (fun φ => φ.mapH n) hcomp)
  have hfun : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) :=
    funext fun x => LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff (g.mapH n) (hf n)).mp (hfun ▸ hh n)

private lemma isQuasiIso_left_of_comp_eq {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hg : g.IsQuasiIso) (hh : h.IsQuasiIso) : f.IsQuasiIso := fun n => by
  have hlin : (g.mapH n).comp (f.mapH n) = h.mapH n :=
    (KChainMap.mapH_comp g f n).symm.trans (congrArg (fun φ => φ.mapH n) hcomp)
  have hfun : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) :=
    funext fun x => LinearMap.congr_fun hlin x
  exact (Function.Bijective.of_comp_iff' (hg n) (f.mapH n)).mp (hfun ▸ hh n)

private lemma isQuasiIso_comp_map {K' : Type u} [CommRing K']
    {A B C : KComplex.{u, u} K'} {f : KChainMap A B} {g : KChainMap B C}
    (hg : g.IsQuasiIso) (hf : f.IsQuasiIso) : (g.comp f).IsQuasiIso := fun n => by
  rw [KChainMap.mapH_comp]
  exact (hg n).comp (hf n)

/-- Pure fixed-`p` quasi-isomorphism `C•_alt(U, Ω^p) ↪ C•(U, Ω^p)` via 2-out-of-3 on
`altDoubleCech U p ↪ pureDoubleCech U U p`! -/
private def altDoubleInclD (U : FinAffineCover X) (p : ℕ) :
    KChainMap (altDoubleCech sX U p).tot (pureDoubleCech sX U.open_ U.open_ p).tot where
  f := fun n => match n with
    | Int.ofNat _ =>
      { toFun := fun c a b h => (c a b h).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | Int.negSucc _ => 0
  comm := fun n => match n with
    | Int.ofNat _ => LinearMap.ext fun c => by funext a b h; cases a <;> cases b <;> rfl
    | Int.negSucc 0 => LinearMap.ext fun _ => rfl
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private def altDoubleEpsCol (U : FinAffineCover X) (p a : ℕ) :
    cechAltSubmodule sX U.open_ p a →ₗ[K] (altDoubleCech sX U p).obj a 0 where
  toFun c := ⟨pureDoubleCechAugV sX U.open_ U.open_ p a c.1, fun β =>
    ⟨fun α hni => by
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        (deRhamSecRes sX inf_le_left p (c.1 α)) = 0
      rw [c.2.1 α hni, map_zero, map_zero],
     fun α σ => by
      change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ σ))) p
          (deRhamSecRes sX inf_le_left p (c.1 (α ∘ σ))) =
        (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm (fun i => U.open_ i ⊓ U.inter β) α σ)) p
            (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
              (deRhamSecRes sX inf_le_left p (c.1 α)))
      rw [c.2.2 α σ, map_zsmul, map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
          deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]⟩⟩
  map_add' _ _ := Subtype.ext (map_add (pureDoubleCechAugV sX U.open_ U.open_ p a) _ _)
  map_smul' r c := Subtype.ext (map_smul (pureDoubleCechAugV sX U.open_ U.open_ p a) r c.1)

private def altDoubleJL (U : FinAffineCover X) (p : ℕ) :
    KChainMap (cechAltPureComplex sX U p) (altDoubleCech sX U p).tot :=
  (altDoubleCech sX U p).augToTot
    (fun a => cechAltSubmodule sX U.open_ p a)
    (fun a => (cechAltBicomplex sX U).dV p a)
    (fun a => (cechAltBicomplex sX U).dV_dV p a)
    (altDoubleEpsCol sX U p)
    (fun a => LinearMap.ext fun c => Subtype.ext (by
      funext α β
      change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
            (deRhamSecRes sX inf_le_left p (c.1 (α ∘ i.succAbove))) =
        deRhamSecRes sX inf_le_left p
          (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (opensInter_le_face U.open_ α i) p (c.1 (α ∘ i.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]))
    (fun a => LinearMap.ext fun c => Subtype.ext (by
      funext α β
      change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
            (deRhamSecRes sX inf_le_left p (c.1 α)) = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
        deRhamSecRes_comp_apply, add_neg_cancel]))

private lemma altDoubleJL_exact0 (U : FinAffineCover X) (p : ℕ)
    (hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin U.m),
      CechAugExact sX (fun j => U.inter α ⊓ U.open_ j) (U.inter α) (fun _ => inf_le_left) p)
    (a : ℕ) (y : (altDoubleCech sX U p).obj a 0)
    (hy : (altDoubleCech sX U p).dV a 0 y = 0) :
    ∃ x : cechAltSubmodule sX U.open_ p a, altDoubleEpsCol sX U p a x = y := by
  have hpt : ∀ α : Fin (a + 1) → Fin U.m, ∃ x : deRhamSec sX (U.inter α) p,
      ∀ β : Fin 1 → Fin U.m, deRhamSecRes sX inf_le_left p x = y.1 α β := by
    intro α
    let colFam : Fin U.m → X.Opens := fun j => U.inter α ⊓ U.open_ j
    let yα : cechObj sX colFam p 0 := fun β =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p (y.1 α β)
    have hyα : cechDiff sX colFam p 0 yα = 0 := by
      funext β
      have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p) h0
      change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p 0 at h1
      rw [map_zero] at h1
      change _ = (0 : deRhamSec sX (opensInter colFam β) p)
      rw [← h1]
      change ∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (opensInter_le_face colFam β j) p
            (deRhamSecRes sX
              (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ (β ∘ j.succAbove))) p
              (y.1 α (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p
          (∑ j : Fin 2, (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
              (y.1 α (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    obtain ⟨x, hx⟩ := (hcolExact a α).exact0 yα hyα
    refine ⟨x, fun β => ?_⟩
    have hβ := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p)
      (congrFun hx β)
    change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p
        (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_left) β) p x) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p
          (y.1 α β)) at hβ
    simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
  choose c hc using hpt
  refine ⟨⟨cechAltProj sX U.open_ p a c, cechAltProj_isAlt sX U.open_ p a c⟩, Subtype.ext ?_⟩
  funext α β
  have haug_comm : pureDoubleCechAugV sX U.open_ U.open_ p a (cechAltProj sX U.open_ p a c) =
      pureDoubleAltProj sX U p a 0 (pureDoubleCechAugV sX U.open_ U.open_ p a c) := by
    funext α' β'
    change deRhamSecRes sX inf_le_left p
        ((((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
          deRhamSecRes sX (le_of_eq (opensInter_comp_perm U.open_ α' σ).symm) p (c (α' ∘ σ))) =
      (((a + 1).factorial : K)⁻¹) • ∑ σ : Equiv.Perm (Fin (a + 1)), (Equiv.Perm.sign σ : ℤ) •
        deRhamSecRes sX (inf_le_inf_right (U.inter β')
          (le_of_eq (opensInter_comp_perm U.open_ α' σ).symm)) p
            (deRhamSecRes sX inf_le_left p (c (α' ∘ σ)))
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by
      rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  have hce : pureDoubleCechAugV sX U.open_ U.open_ p a c = y.1 := by
    funext α' β'; exact hc α' β'
  change pureDoubleCechAugV sX U.open_ U.open_ p a (cechAltProj sX U.open_ p a c) α β = y.1 α β
  rw [haug_comm, hce, pureDoubleAltProj_of_mem sX U p a 0 y.2]

private lemma altDoubleJL_exactSucc (U : FinAffineCover X) (p : ℕ)
    (hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin U.m),
      CechAugExact sX (fun j => U.inter α ⊓ U.open_ j) (U.inter α) (fun _ => inf_le_left) p)
    (a b : ℕ) (y : (altDoubleCech sX U p).obj a (b + 1))
    (hy : (altDoubleCech sX U p).dV a (b + 1) y = 0) :
    ∃ z : (altDoubleCech sX U p).obj a b, (altDoubleCech sX U p).dV a b z = y := by
  have hpt : ∀ α : Fin (a + 1) → Fin U.m, ∃ zα : (β : Fin (b + 1) → Fin U.m) →
      deRhamSec sX (U.inter α ⊓ U.inter β) p,
      ∀ β : Fin (b + 2) → Fin U.m,
        ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
            (zα (β ∘ j.succAbove)) = y.1 α β := by
    intro α
    let colFam : Fin U.m → X.Opens := fun j => U.inter α ⊓ U.open_ j
    let yα : cechObj sX colFam p (b + 1) := fun β =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p (y.1 α β)
    have hyα : cechDiff sX colFam p (b + 1) yα = 0 := by
      funext β
      have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p) h0
      change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p 0 at h1
      rw [map_zero] at h1
      change _ = (0 : deRhamSec sX (opensInter colFam β) p)
      rw [← h1]
      change ∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (opensInter_le_face colFam β j) p
            (deRhamSecRes sX
              (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ (β ∘ j.succAbove))) p
              (y.1 α (β ∘ j.succAbove))) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p
          (∑ j : Fin (b + 3), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
              (y.1 α (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    obtain ⟨z', hz'⟩ := (hcolExact a α).exactSucc b yα hyα
    refine ⟨fun β =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p (z' β),
      fun β => ?_⟩
    have hβ := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p)
      (congrFun hz' β)
    have hβ' : deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p
        (cechDiff sX colFam p b z' β) = y.1 α β := by
      simpa [yα, deRhamSecRes_comp_apply, deRhamSecRes_id] using hβ
    rw [← hβ']
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
          (deRhamSecRes sX
            (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ (β ∘ j.succAbove)).symm) p
            (z' (β ∘ j.succAbove))) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β).symm) p
        (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (opensInter_le_face colFam β j) p (z' (β ∘ j.succAbove)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  choose z hz using hpt
  refine ⟨⟨pureDoubleAltProj sX U p a b z, pureDoubleAltProj_mem sX U p a b z⟩, Subtype.ext ?_⟩
  change pureDoubleCechDV sX U.open_ U.open_ p a b (pureDoubleAltProj sX U p a b z) = y.1
  rw [← pureDoubleAltProj_comm_dV]
  have hdz : pureDoubleCechDV sX U.open_ U.open_ p a b z = y.1 := by
    funext α β; exact hz α β
  rw [hdz, pureDoubleAltProj_of_mem sX U p a (b + 1) y.2]

private def altDoubleEpsRow (U : FinAffineCover X) (p b : ℕ) :
    cechObj sX U.open_ p b →ₗ[K] (altDoubleCech sX U p).obj 0 b where
  toFun c := ⟨pureDoubleCechAugD sX U.open_ U.open_ p b c, fun β =>
    isAltCech_zero sX (fun i => U.open_ i ⊓ U.inter β) p _⟩
  map_add' _ _ := Subtype.ext (map_add (pureDoubleCechAugD sX U.open_ U.open_ p b) _ _)
  map_smul' r c := Subtype.ext (map_smul (pureDoubleCechAugD sX U.open_ U.open_ p b) r c)

private def altDoubleJR (U : FinAffineCover X) (p : ℕ) :
    KChainMap (cechCohomComplex sX U.open_ p) (altDoubleCech sX U p).tot :=
  (altDoubleCech sX U p).augRowToTot (cechObj sX U.open_ p) (cechDiff sX U.open_ p)
    (cechDiff_comp_cechDiff sX U.open_ p) (altDoubleEpsRow sX U p)
    (fun b => LinearMap.ext fun c => Subtype.ext (by
      funext α β
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
          deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face U.open_ β j)) p
            (deRhamSecRes sX inf_le_right p (c (β ∘ j.succAbove))) =
        deRhamSecRes sX inf_le_right p
          (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
            deRhamSecRes sX (opensInter_le_face U.open_ β j) p (c (β ∘ j.succAbove)))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]))
    (fun b => LinearMap.ext fun c => Subtype.ext (by
      funext α β
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
            (deRhamSecRes sX inf_le_right p (c β)) = 0
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
        deRhamSecRes_comp_apply, add_neg_cancel]))

private lemma altDoubleJR_exact0 (U : FinAffineCover X) (p : ℕ)
    (hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin U.m),
      CechAugExact sX (fun i => U.open_ i ⊓ U.inter β) (U.inter β) (fun _ => inf_le_right) p)
    (b : ℕ) (y : (altDoubleCech sX U p).obj 0 b)
    (hy : (altDoubleCech sX U p).dH 0 b y = 0) :
    ∃ x : cechObj sX U.open_ p b, altDoubleEpsRow sX U p b x = y := by
  have hpt : ∀ β : Fin (b + 1) → Fin U.m, ∃ x : deRhamSec sX (U.inter β) p,
      ∀ α : Fin 1 → Fin U.m, deRhamSecRes sX inf_le_right p x = y.1 α β := by
    intro β
    let rowFam : Fin U.m → X.Opens := fun i => U.open_ i ⊓ U.inter β
    let yβ : cechObj sX rowFam p 0 := fun α =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p (y.1 α β)
    have hyβ : cechDiff sX rowFam p 0 yβ = 0 := by
      funext α
      have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p) h0
      change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p 0 at h1
      rw [map_zero] at h1
      change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
      rw [← h1]
      change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (opensInter_le_face rowFam α i) p
            (deRhamSecRes sX
              (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ i.succAbove))) p
              (y.1 (α ∘ i.succAbove) β)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
          (∑ i : Fin 2, (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
              (y.1 (α ∘ i.succAbove) β))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    obtain ⟨x, hx⟩ := (hrowExact b β).exact0 yβ hyβ
    refine ⟨x, fun α => ?_⟩
    have hα := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p)
      (congrFun hx α)
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
        (deRhamSecRes sX (opensInter_le_of_le (fun _ => inf_le_right) α) p x) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
          (y.1 α β)) at hα
    simpa [deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
  choose c hc using hpt
  exact ⟨c, Subtype.ext (by funext α β; exact hc β α)⟩

private lemma altDoubleJR_exactSucc (U : FinAffineCover X) (p : ℕ)
    (hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin U.m),
      CechAugExact sX (fun i => U.open_ i ⊓ U.inter β) (U.inter β) (fun _ => inf_le_right) p)
    (a b : ℕ) (y : (altDoubleCech sX U p).obj (a + 1) b)
    (hy : (altDoubleCech sX U p).dH (a + 1) b y = 0) :
    ∃ z : (altDoubleCech sX U p).obj a b, (altDoubleCech sX U p).dH a b z = y := by
  have hpt : ∀ β : Fin (b + 1) → Fin U.m, ∃ zβ : (α : Fin (a + 1) → Fin U.m) →
      deRhamSec sX (U.inter α ⊓ U.inter β) p,
      ∀ α : Fin (a + 2) → Fin U.m,
        ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
            (zβ (α ∘ i.succAbove)) = y.1 α β := by
    intro β
    let rowFam : Fin U.m → X.Opens := fun i => U.open_ i ⊓ U.inter β
    let yβ : cechObj sX rowFam p (a + 1) := fun α =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p (y.1 α β)
    have hyβ : cechDiff sX rowFam p (a + 1) yβ = 0 := by
      funext α
      have h0 := congrFun (congrFun (congrArg Subtype.val hy) α) β
      have h1 := congrArg
        (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p) h0
      change _ = deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p 0 at h1
      rw [map_zero] at h1
      change _ = (0 : deRhamSec sX (opensInter rowFam α) p)
      rw [← h1]
      change ∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (opensInter_le_face rowFam α i) p
            (deRhamSecRes sX
              (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ i.succAbove))) p
              (y.1 (α ∘ i.succAbove) β)) =
        deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
          (∑ i : Fin (a + 3), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
              (y.1 (α ∘ i.succAbove) β))
      simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
    obtain ⟨z', hz'⟩ := (hrowExact b β).exactSucc a yβ hyβ
    refine ⟨fun α =>
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p (z' α),
      fun α => ?_⟩
    have hα := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p)
      (congrFun hz' α)
    have hα' : deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
        (cechDiff sX rowFam p a z' α) = y.1 α β := by
      simpa [yβ, deRhamSecRes_comp_apply, deRhamSecRes_id] using hα
    rw [← hα']
    change ∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (U.inter β) (opensInter_le_face U.open_ α i)) p
          (deRhamSecRes sX
            (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) (α ∘ i.succAbove)).symm) p
            (z' (α ∘ i.succAbove))) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α).symm) p
        (∑ i : Fin (a + 2), (-1 : ℤ) ^ i.1 •
          deRhamSecRes sX (opensInter_le_face rowFam α i) p (z' (α ∘ i.succAbove)))
    simp_rw [map_sum, map_zsmul, deRhamSecRes_comp_apply]
  choose z hz using hpt
  let z' : pureDoubleCechObj sX U.open_ U.open_ p a b := fun α β => z β α
  refine ⟨⟨pureDoubleAltProj sX U p a b z', pureDoubleAltProj_mem sX U p a b z'⟩, Subtype.ext ?_⟩
  change pureDoubleCechDH sX U.open_ U.open_ p a b (pureDoubleAltProj sX U p a b z') = y.1
  rw [← pureDoubleAltProj_comm_dH]
  have hdz : pureDoubleCechDH sX U.open_ U.open_ p a b z' = y.1 := by
    funext α β; exact hz β α
  rw [hdz, pureDoubleAltProj_of_mem sX U p (a + 1) b y.2]

private theorem cechAltPureIncl_isQuasiIso [X.IsSeparated] (U : FinAffineCover X) (p : ℕ) :
    (cechAltPureIncl sX U p).IsQuasiIso := by
  have hcolExact : ∀ (a : ℕ) (α : Fin (a + 1) → Fin U.m),
      CechAugExact sX (fun j => U.inter α ⊓ U.open_ j) (U.inter α) (fun _ => inf_le_left) p := by
    intro a α
    have hcov : ⨆ j : Fin U.m, (U.inter α ⊓ U.open_ j) = U.inter α := by
      apply Opens.ext; ext x
      change x ∈ (⨆ j : Fin U.m, U.inter α ⊓ U.open_ j) ↔ x ∈ U.inter α
      simp only [Opens.mem_iSup, Opens.mem_inf]
      refine ⟨fun ⟨_, h1, _⟩ => h1, fun hx => ?_⟩
      have hxU : x ∈ ⨆ j : Fin U.m, U.open_ j := by rw [U.covers]; trivial
      rw [Opens.mem_iSup] at hxU
      obtain ⟨j, hj⟩ := hxU
      exact ⟨j, hx, hj⟩
    exact cechAugExact_of_affine sX (U.inter_isAffine α) (fun j => U.inter α ⊓ U.open_ j)
      (fun j => (U.inter_isAffine α).inf (U.isAffine j)) hcov p
  have hrowExact : ∀ (b : ℕ) (β : Fin (b + 1) → Fin U.m),
      CechAugExact sX (fun i => U.open_ i ⊓ U.inter β) (U.inter β) (fun _ => inf_le_right) p := by
    intro b β
    have hcov : ⨆ i : Fin U.m, (U.open_ i ⊓ U.inter β) = U.inter β := by
      apply Opens.ext; ext x
      change x ∈ (⨆ i : Fin U.m, U.open_ i ⊓ U.inter β) ↔ x ∈ U.inter β
      simp only [Opens.mem_iSup, Opens.mem_inf]
      refine ⟨fun ⟨_, _, h2⟩ => h2, fun hx => ?_⟩
      have hxU : x ∈ ⨆ i : Fin U.m, U.open_ i := by rw [U.covers]; trivial
      rw [Opens.mem_iSup] at hxU
      obtain ⟨i, hi⟩ := hxU
      exact ⟨i, hi, hx⟩
    exact cechAugExact_of_affine sX (U.inter_isAffine β) (fun i => U.open_ i ⊓ U.inter β)
      (fun i => (U.isAffine i).inf (U.inter_isAffine β)) hcov p
  have hqisColFull := pureDoubleCechColMap_isQuasiIso sX U.open_ U.open_ p hcolExact
  have hqisRowFull := pureDoubleCechRowMap_isQuasiIso sX U.open_ U.open_ p hrowExact
  have hjL' : (altDoubleJL sX U p).IsQuasiIso := by
    refine (altDoubleCech sX U p).augToTot_isQuasiIso _ _ _ (altDoubleEpsCol sX U p) _ _ ?_
      (altDoubleJL_exact0 sX U p hcolExact) (altDoubleJL_exactSucc sX U p hcolExact)
    intro a c₁ c₂ hEq
    apply Subtype.ext
    funext α
    refine (hcolExact a α).inj ?_
    funext β
    have h0 := congrFun (congrFun (congrArg Subtype.val hEq) α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p) h0
    change deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₁.1 α)) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_left_fam (U.inter α) U.open_ β)) p
        (deRhamSecRes sX inf_le_left p (c₂.1 α)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  have hjR' : (altDoubleJR sX U p).IsQuasiIso := by
    refine (altDoubleCech sX U p).augRowToTot_isQuasiIso _ _ _ (altDoubleEpsRow sX U p) _ _ ?_
      (altDoubleJR_exact0 sX U p hrowExact) (altDoubleJR_exactSucc sX U p hrowExact)
    intro b c₁ c₂ hEq
    funext β
    refine (hrowExact b β).inj ?_
    funext α
    have h0 := congrFun (congrFun (congrArg Subtype.val hEq) α) β
    have h1 := congrArg
      (deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p) h0
    change deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        (deRhamSecRes sX inf_le_right p (c₁ β)) =
      deRhamSecRes sX (le_of_eq (opensInter_inf_right_fam U.open_ (U.inter β) α)) p
        (deRhamSecRes sX inf_le_right p (c₂ β)) at h1
    rw [deRhamSecRes_comp_apply, deRhamSecRes_comp_apply] at h1
    exact h1
  have hsqR : (altDoubleInclD sX U p).comp (altDoubleJR sX U p) =
      pureDoubleCechRowMap sX U.open_ U.open_ p := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat m =>
      refine LinearMap.ext fun c => ?_
      funext a b h
      cases a with
      | zero =>
        have hb : b = m := by have := h.down; omega
        subst hb; rfl
      | succ a' => rfl
  have hsqL : (altDoubleInclD sX U p).comp (altDoubleJL sX U p) =
      (pureDoubleCechColMap sX U.open_ U.open_ p).comp (cechAltPureIncl sX U p) :=
    augToTot_comp_map (altDoubleCech sX U p) (pureDoubleCech sX U.open_ U.open_ p)
      (fun a b => { toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      _ _ _ _ _ _ (altDoubleEpsCol sX U p) _ _ (pureDoubleCechAugV sX U.open_ U.open_ p) _ _
      (altDoubleInclD sX U p) (fun _ _ _ _ _ => rfl) (cechAltPureIncl sX U p) (fun _ _ => rfl)
  have hinclD : (altDoubleInclD sX U p).IsQuasiIso := isQuasiIso_of_comp_eq hsqR hjR' hqisRowFull
  exact isQuasiIso_left_of_comp_eq hsqL.symm hqisColFull (isQuasiIso_comp_map hinclD hjL')

/-- Kernel sub-bicomplex `ker(Alt)` of `cechDeRhamBicomplex sX U`. -/
private def altKerBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := LinearMap.ker (cechAltProj sX U.open_ p q)
  dH p q :=
    { toFun := fun c => ⟨cechDeRhamDH sX U p q c.1, by
        rw [LinearMap.mem_ker]
        funext α
        change cechAltProj sX U.open_ (p + 1) q
            (fun γ => deRhamDiff K (Sec sX (opensInter U.open_ γ)) p (c.1 γ)) α = 0
        rw [← cechAltProj_comm_deRhamDiff sX U.open_ p q c.1 α,
            LinearMap.mem_ker.mp c.2]
        exact map_zero _⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (cechDeRhamDH sX U p q) c₁.1 c₂.1)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDeRhamDH sX U p q) r c.1) }
  dV p q :=
    { toFun := fun c => ⟨cechDiff sX U.open_ p q c.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) c.1
        change cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q c.1) =
          cechDiff sX U.open_ p q (cechAltProj sX U.open_ p q c.1) at hc
        rw [hc, LinearMap.mem_ker.mp c.2, map_zero]⟩
      map_add' := fun c₁ c₂ => Subtype.ext (map_add (cechDiff sX U.open_ p q) c₁.1 c₂.1)
      map_smul' := fun r c => Subtype.ext (map_smul (cechDiff sX U.open_ p q) r c.1) }
  dH_dH p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dH_dH p q) c.1)
  dV_dV p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).dV_dV p q) c.1)
  comm p q := LinearMap.ext fun c => Subtype.ext
    (LinearMap.congr_fun ((cechDeRhamBicomplex sX U).comm p q) c.1)

/-- **Char-0 Alternating Quasi-Isomorphism:** On any separated `K`-scheme over a
char-0 field `K`, `cechAltIncl : Tot(C•_alt(U, Ω•)) → Tot(C•(U, Ω•))` is a quasi-isomorphism! -/
theorem cechAltIncl_isQuasiIso [X.IsSeparated] (U : FinAffineCover X) :
    (cechAltIncl sX U).IsQuasiIso := by
  -- Every column of `altKerBicomplex sX U` is exact (0 at `q = 0`, acyclic at `q + 1`),
  -- hence `Tot(altKerBicomplex sX U)` is acyclic by `augToTot_isQuasiIso` with zero complex!
  let Z : ℕ → Type u := fun _ => (⊥ : Submodule K (cechObj sX U.open_ 0 0))
  let hqisKer := (altKerBicomplex sX U).augToTot_isQuasiIso Z (fun _ => 0)
    (fun _ => LinearMap.ext fun _ => rfl) (fun _ => 0)
    (fun _ => LinearMap.ext fun _ => Subtype.ext (by
      change cechDeRhamDH sX U _ 0 0 = 0; exact map_zero _))
    (fun _ => LinearMap.ext fun _ => Subtype.ext (by
      change cechDiff sX U.open_ _ 0 0 = 0; exact map_zero _))
    (fun _ x₁ x₂ _ => Subsingleton.elim x₁ x₂)
    (fun p y _ => ⟨0, Subtype.ext (by
      have hy := LinearMap.mem_ker.mp y.2
      rw [cechAltProj_zero_eq_id] at hy
      exact hy.symm)⟩)
    (fun p q y hy => by
      have hy' : (cechCohomComplex sX U.open_ p).d (Int.ofNat (q + 1)) y.1 = 0 :=
        congrArg Subtype.val hy
      have hpure := cechAltPureIncl_isQuasiIso sX U p (Int.ofNat (q + 1))
      have hret_comp : (cechAltPureRetract sX U p).mapH (Int.ofNat (q + 1)) ∘
          (cechAltPureIncl sX U p).mapH (Int.ofNat (q + 1)) = id := by
        have := congrArg (fun φ => (φ.mapH (Int.ofNat (q + 1)) : _ → _))
          (cechAltPureRetract_comp_incl sX U p)
        simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
      have hret_bij : Function.Bijective
          ((cechAltPureRetract sX U p).mapH (Int.ofNat (q + 1))) :=
        (Function.Bijective.of_comp_iff _ hpure).mp (hret_comp ▸ Function.bijective_id)
      have hcls0 : (cechAltPureRetract sX U p).mapH (Int.ofNat (q + 1))
          (KComplex.mkH (cechCohomComplex sX U.open_ p) (Int.ofNat (q + 1)) y.1 hy') = 0 := by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        let yval : (cechCohomComplex sX U.open_ p).obj (Int.ofNat (q + 1)) := y.1
        have hval : (cechAltPureRetract sX U p).f (Int.ofNat (q + 1)) yval = 0 :=
          Subtype.ext (LinearMap.mem_ker.mp y.2)
        have hzero : (⟨(cechAltPureRetract sX U p).f (Int.ofNat (q + 1)) yval, by
            simp only [KComplex.cycles, LinearMap.mem_ker]
            rw [(cechAltPureRetract sX U p).comm_apply _ yval, hy', map_zero]⟩ :
            (cechAltPureComplex sX U p).cycles (Int.ofNat (q + 1))) = 0 := Subtype.ext hval
        change (⟨(cechAltPureRetract sX U p).f (Int.ofNat (q + 1)) yval, _⟩ :
            (cechAltPureComplex sX U p).cycles (Int.ofNat (q + 1))) ∈ _
        rw [hzero]
        exact Submodule.zero_mem _
      have hy_cls0 : KComplex.mkH (cechCohomComplex sX U.open_ p) (Int.ofNat (q + 1)) y.1 hy' = 0 :=
        hret_bij.1 (hcls0.trans (map_zero _).symm)
      have hmem : y.1 ∈ (cechCohomComplex sX U.open_ p).boundaries (Int.ofNat (q + 1)) := by
        have hbic : (⟨y.1, hy'⟩ : (cechCohomComplex sX U.open_ p).cycles (Int.ofNat (q + 1))) ∈
            (cechCohomComplex sX U.open_ p).boundariesInCycles (Int.ofNat (q + 1)) :=
          (Submodule.Quotient.mk_eq_zero _).mp hy_cls0
        exact Submodule.mem_comap.mp hbic
      obtain ⟨b, hb⟩ :=
        (KComplex.mem_boundaries_succ_iff (cechCohomComplex sX U.open_ p) q y.1).mp hmem
      let b' : cechObj sX U.open_ p q := b
      refine ⟨⟨b' - cechAltProj sX U.open_ p q b', by
        rw [LinearMap.mem_ker, map_sub,
            cechAltProj_of_isAlt sX U.open_ p q _ (cechAltProj_isAlt sX U.open_ p q b'),
            sub_self]⟩, Subtype.ext ?_⟩
      change cechDiff sX U.open_ p q (b' - cechAltProj sX U.open_ p q b') = y.1
      have hcomm := LinearMap.congr_fun (cechAltProj_comm_cechDiff sX U.open_ p q) b'
      change cechAltProj sX U.open_ p (q + 1) (cechDiff sX U.open_ p q b') =
        cechDiff sX U.open_ p q (cechAltProj sX U.open_ p q b') at hcomm
      have hdb : cechDiff sX U.open_ p q b' = y.1 := hb
      rw [map_sub, ← hcomm, hdb, LinearMap.mem_ker.mp y.2, sub_zero])
  -- Now deduce `Function.Bijective ((cechAltIncl sX U).mapH n)`!
  intro n
  have hcomp : (cechAltRetract sX U).mapH n ∘ (cechAltIncl sX U).mapH n = id := by
    have := congrArg (fun φ => (φ.mapH n : _ → _)) (cechAltRetract_comp_incl sX U)
    simpa [KChainMap.mapH_comp, KChainMap.mapH_id] using this
  refine ⟨Function.HasLeftInverse.injective ⟨_, congrFun hcomp⟩, ?_⟩
  intro xcls
  induction xcls using Submodule.Quotient.induction_on with | H x =>
  refine ⟨(cechAltRetract sX U).mapH n (Submodule.Quotient.mk x), ?_⟩
  cases n with
  | negSucc k =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
  | ofNat m =>
    have hZsub : Subsingleton ((KComplex.ofNat (K := K) Z (fun _ => 0)
        (fun _ => LinearMap.ext fun _ => rfl)).H (Int.ofNat m)) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | H a =>
      induction b using Submodule.Quotient.induction_on with | H b =>
      congr 1; apply Subtype.ext
      exact Subsingleton.elim (α := Z m) a.1 b.1
    have hKsub : Subsingleton ((altKerBicomplex sX U).tot.H (Int.ofNat m)) :=
      @Equiv.subsingleton _ _ (hqisKer.equiv (Int.ofNat m)).symm.toEquiv hZsub
    -- Helper: underlying value of `totD` on `altKerBicomplex` agrees with `totD` on `cechDeRhamBicomplex`
    have htotD_val : ∀ (k : ℕ) (v : (altKerBicomplex sX U).totObj k) (p q : ℕ)
        (h : PLift (p + q = k + 1)),
        ((altKerBicomplex sX U).totD k v p q h).1 =
          (cechDeRhamBicomplex sX U).totD k (fun p' q' h' => (v p' q' h').1) p q h := by
      intro k v p q h
      cases p <;> cases q <;> rfl
    -- Build `w := x - incl (Alt x)` in `(altKerBicomplex sX U).tot.obj (Int.ofNat m)`:
    let x0 : (cechDeRhamBicomplex sX U).totObj m := x.1
    let y0 : (cechDeRhamBicomplex sX U).totObj m :=
      (cechAltIncl sX U).f (Int.ofNat m) ((cechAltRetract sX U).f (Int.ofNat m) x0)
    let diff : (cechDeRhamBicomplex sX U).totObj m := x0 - y0
    let w : (altKerBicomplex sX U).totObj m := fun p q h =>
      let xpq : cechObj sX U.open_ p q := x0 p q h
      ⟨xpq - cechAltProj sX U.open_ p q xpq, by
        rw [LinearMap.mem_ker, map_sub,
            cechAltProj_of_isAlt sX U.open_ p q _ (cechAltProj_isAlt sX U.open_ p q _),
            sub_self]⟩
    have hw_val : (fun p q h => (w p q h).1) = diff := by
      funext p q h; rfl
    have hw_cocyc : (altKerBicomplex sX U).tot.d (Int.ofNat m) w = 0 := by
      have hd_sub : (cechDeRhamBicomplex sX U).totD m diff = 0 := by
        change (cechDeRhamComplex sX U).d (Int.ofNat m)
          (x.1 - (cechAltIncl sX U).f (Int.ofNat m) ((cechAltRetract sX U).f (Int.ofNat m) x.1)) = 0
        rw [map_sub, x.2, (cechAltIncl sX U).comm_apply, (cechAltRetract sX U).comm_apply,
            x.2, map_zero, map_zero, sub_self]
      funext p q h
      apply Subtype.ext
      change ((altKerBicomplex sX U).totD m w p q h).1 = 0
      rw [htotD_val, hw_val]
      exact congrFun (congrFun (congrFun hd_sub p) q) h
    have hw_mem : w ∈ (altKerBicomplex sX U).tot.boundaries (Int.ofNat m) :=
      (KComplex.H_subsingleton_iff (altKerBicomplex sX U).tot (Int.ofNat m)).mp hKsub hw_cocyc
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [eq_comm, Submodule.Quotient.eq]
    apply Submodule.mem_comap.mpr
    change diff ∈ (cechDeRhamComplex sX U).boundaries (Int.ofNat m)
    cases m with
    | zero =>
      obtain ⟨z, hz⟩ := hw_mem
      have hz0 : z = PUnit.unit := rfl
      subst hz0
      have hw0 : w = 0 := by
        have h0 : (altKerBicomplex sX U).tot.dEq (sub_add_cancel (0 : ℤ) 1) PUnit.unit = 0 := rfl
        rw [h0] at hz; exact hz.symm
      have hdiff0 : diff = 0 := by
        rw [← hw_val]; funext p q h
        exact congrArg Subtype.val (congrFun (congrFun (congrFun hw0 p) q) h)
      rw [hdiff0]
      exact Submodule.zero_mem _
    | succ m' =>
      obtain ⟨u, hu⟩ :=
        (KComplex.mem_boundaries_succ_iff (altKerBicomplex sX U).tot m' w).mp hw_mem
      let u0 : (altKerBicomplex sX U).totObj m' := u
      refine (KComplex.mem_boundaries_succ_iff (cechDeRhamComplex sX U) m' diff).mpr
        ⟨fun p q h => (u0 p q h).1, ?_⟩
      funext p q h
      rw [← hw_val]
      change (cechDeRhamBicomplex sX U).totD m' (fun p' q' h' => (u0 p' q' h').1) p q h = (w p q h).1
      rw [← htotD_val]
      exact congrArg Subtype.val (congrFun (congrFun (congrFun hu p) q) h)

end AlternatingCechProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry

universe u

theorem solution {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated]
    (U : HodgeComputer.CechDeRham.FinAffineCover X) :
    (HodgeComputer.CechDeRham.cechAltIncl sX U).IsQuasiIso :=
  HodgeComputer.CechDeRham.cechAltIncl_isQuasiIso sX U
