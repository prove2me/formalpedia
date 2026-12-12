-- Prove2me | Definitions.hex_95.hex_1e.Def_ECRetention
-- name    : ECRetention
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:26:48.41972+00:00
-- url     : https://prove2.me/theorems/951e0eb2-f196-50c7-bc25-0aea39ab5481
-- title:
--   Averaging the retained entropy over choices
-- statement:
--   Pairing each choice of positions with its complement converts the uncertainty bound for measurement histories into a lower bound on mean retained entropy. Averaging the settings reproduces the actual channel distribution. For $n$ uses the resulting bound is $nb/1656$ bits.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.2–A.3, pp. 13–17.

import Definitions.hex_61.hex_be.Def_ECSite

-- EntanglementCost.Binary.Boxes
/-! Products of label subspaces and their coordinatewise operations. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {V I : Type} [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

def box (S : I → Submodule K V) : Submodule K (I → V) where
  carrier := {x | ∀ i, x i ∈ S i}
  zero_mem' := fun i => (S i).zero_mem
  add_mem' := fun hx hy i => (S i).add_mem (hx i) (hy i)
  smul_mem' := fun a _ hx i => (S i).smul_mem a (hx i)

omit [Fintype I] [DecidableEq I] in
theorem box_mem (S : I → Submodule K V) (x : I → V) :
    x ∈ box S ↔ ∀ i, x i ∈ S i := Iff.rfl

omit [Fintype I] [DecidableEq I] in
theorem box_mono {S T : I → Submodule K V} (h : ∀ i, S i ≤ T i) : box S ≤ box T :=
  fun _ hx i => h i (hx i)

omit [Fintype I] [DecidableEq I] in
theorem box_bot : box (fun _ : I => (⊥:Submodule K V)) = ⊥ := by
  exact eq_bot_iff.mpr fun _ h => funext fun i => h i

omit [Fintype I] [DecidableEq I] in
theorem box_inf (S T : I → Submodule K V) : box S ⊓ box T = box (fun i => S i ⊓ T i) :=
  le_antisymm (fun _ h i => ⟨h.1 i,h.2 i⟩) (fun _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩)

omit [Fintype I] [DecidableEq I] in
theorem box_sup (S T : I → Submodule K V) : box S ⊔ box T = box (fun i => S i ⊔ T i) := by
  refine le_antisymm (sup_le (box_mono (fun _ => le_sup_left)) (box_mono (fun _ => le_sup_right))) ?_
  intro x hx
  choose y hy z hz h using fun i => Submodule.mem_sup.mp (hx i)
  exact Submodule.mem_sup.mpr ⟨y,hy,z,hz,funext h⟩

def boxEquiv (S : I → Submodule K V) : box S ≃ₗ[K] (∀ i, S i) where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun y := ⟨fun i => (y i).val,fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype V]

theorem box_card (S : I → Submodule K V) :
    Fintype.card (box S) = ∏ i, Fintype.card (S i) := by
  rw [Fintype.card_congr (boxEquiv S).toEquiv,Fintype.card_pi]

omit [DecidableEq I] in
theorem box_dim (S : I → Submodule K V) :
    finrank K (box S) = ∑ i, finrank K (S i) :=
  (boxEquiv S).finrank_eq.trans (Module.finrank_pi_fintype _)

omit [Fintype V] [Fintype I] in
theorem single_mem_box (S : I → Submodule K V) (i : I) {v : V} (h : v ∈ S i) :
    Pi.single i v ∈ box S := by
  intro j
  by_cases e : j = i
  · subst j; simpa using h
  · simp [e]

variable (B : LinearMap.BilinForm K V)

omit [Fintype V] in
theorem word_single (i : I) (v : V) (x : I → V) :
    wordForm B I (Pi.single i v) x = B v (x i) := by
  rw [word_apply,sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

omit [Fintype V] in
theorem box_perp (S : I → Submodule K V) :
    (wordForm B I).orthogonal (box S) = box (fun i => B.orthogonal (S i)) := by
  ext x
  constructor
  · intro h i v hv
    exact (word_single B i v x).symm.trans (h _ (single_mem_box S i hv))
  · intro h y hy
    change wordForm B I y x = 0
    rw [word_apply]
    exact sum_eq_zero fun i _ => h i _ (hy i)

omit [Fintype V] in
theorem box_nd (alt : B.IsAlt) (S : I → Submodule K V)
    (nd : ∀ i, (B.restrict (S i)).Nondegenerate) :
    ((wordForm B I).restrict (box S)).Nondegenerate := by
  apply (show ((wordForm B I).restrict (box S)).IsAlt from
    fun x => word_alt B alt x.val).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  refine Subtype.ext (funext fun i => ?_)
  have h : (⟨x.val i,x.property i⟩ : S i) = 0 := by
    apply (nd i).1
    intro y
    exact (word_at B x.val i y.val).symm.trans (hx ⟨_,single_mem_box S i y.property⟩)
  exact congrArg Subtype.val h

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Ports
/-! Coordinates on the individual control and graph registers. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset Module
open scoped Classical
variable {b : ℕ}

def ctl (k : Fin 2) : Control b →ₗ[K] Labels b :=
  (LinearMap.single K (fun _ => Control b) k).prod 0

def gph (i : Fin 6) : Space b →ₗ[K] Labels b :=
  (0 : Space b →ₗ[K] (Fin 2 → Control b)).prod (LinearMap.single K (fun _ => Space b) i)

theorem ctl_mem (k : Fin 2) (x : Control b) : ctl k x ∈ blockSpace b (.inl k) := by
  rw [blockSpace,selected_iff]
  exact ⟨fun j h => by simp [ctl,show j ≠ k by simpa using h],fun _ _ => rfl⟩

theorem gph_mem (i : Fin 6) (x : Space b) : gph i x ∈ blockSpace b (.inr i) := by
  rw [blockSpace,selected_iff]
  exact ⟨fun _ _ => rfl,fun j h => by simp [gph,show j ≠ i by simpa using h]⟩

theorem ctl_eq (k : Fin 2) {x : Labels b} (hx : x ∈ blockSpace b (.inl k)) :
    ctl k (x.1 k) = x := by
  rw [blockSpace,selected_iff] at hx
  apply Prod.ext
  · funext j
    by_cases hj : j = k
    · subst j; simp [ctl]
    · simp [ctl,hj,hx.1 j (by simpa using hj)]
  · exact funext fun j => (hx.2 j (by simp)).symm

theorem gph_eq (i : Fin 6) {x : Labels b} (hx : x ∈ blockSpace b (.inr i)) :
    gph i (x.2 i) = x := by
  rw [blockSpace,selected_iff] at hx
  apply Prod.ext
  · exact funext fun j => (hx.1 j (by simp)).symm
  · funext j
    by_cases hj : j = i
    · subst j; simp [gph]
    · simp [gph,hj,hx.2 j (by simpa using hj)]

theorem physical_ctl (L : Parities b) (k j : Fin 2) (x : Control b) :
    physical L k (ctl j x) = if k = j then x else 0 := by
  by_cases h : k = j <;> simp [physical,ctl,h]

theorem physical_gph (L : Parities b) (k : Fin 2) (i : Fin 6) (x : Space b) :
    physical L k (gph i x) = L k i x := by
  change 0 + (∑ j, L k j ((Pi.single i x : Fin 6 → Space b) j)) = _
  rw [zero_add,sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

variable (e : Even b) (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

theorem binary_alt : (binaryForm e A C h).IsAlt :=
  commutation_alt _ _ _ _ (fun _ => symplectic_alt _) (symplectic_alt _)

theorem binary_nd : (binaryForm e A C h).Nondegenerate :=
  commutation_nd _ _ _ _ (fun _ => symplectic_alt _) (symplectic_alt _)
    (fun _ => symplectic_nd _) (symplectic_nd _)

theorem binary_block (i : Block) :
    ((binaryForm e A C h).restrict (blockSpace b i)).Nondegenerate :=
  block_nd _ _ _ _ (fun _ => symplectic_nd _) (fun _ => symplectic_alt _)
    (symplectic_nd _) (symplectic_alt _) (parities_iso A C) i

theorem ctl_pair (k : Fin 2) (x : Control b) (z : Labels b) :
    binaryForm e A C h (ctl k x) z = controlForm b (physical (parities A C) k z) x := by
  rw [binaryForm,commutation_apply,sum_eq_single k]
  · rw [physical_ctl,if_pos rfl]; simp [ctl]
  · intro j _ hj; simp [physical_ctl,hj]
  · simp

theorem different (k l : Fin 2) (ne : k ≠ l) :
    blockSpace b (.inl l) ≤ (binaryForm e A C h).orthogonal (blockSpace b (.inl k)) := by
  intro y hy x hx
  change binaryForm e A C h x y = 0
  rw [← ctl_eq k hx,← ctl_eq l hy,ctl_pair,physical_ctl,if_neg ne,map_zero,LinearMap.zero_apply]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Sections
/-! The subspaces specified by a mask and one block at each site. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ} (e : Even b)
  (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

def mask (b : ℕ) (v : Finset I) (r : I → Block) :=
  box fun i => if i ∈ v then blockSpace b (r i) else ⊥

def controls (b : ℕ) (v : Finset I) (c : I → Fin 2) := mask b v (fun i => .inl (c i))
def graphs (b : ℕ) (v : Finset I) (s : I → Fin 6) := mask b v (fun i => .inr (s i))

def branchWord (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) (i : I) : Block :=
  if i ∈ v then .inr (s i) else .inl (c i)

theorem branch_space (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    graphs b v s ⊔ controls b vᶜ c = box (fun i => blockSpace b (branchWord v c s i)) := by
  unfold graphs controls mask
  rw [box_sup]
  congr 1
  funext i
  by_cases hi : i ∈ v <;> simp [hi,branchWord]

omit [Fintype I] in
theorem at_site (v : Finset I) (r : I → Block) {i : I} (hi : i ∈ v)
    {x : Labels b} (hx : x ∈ blockSpace b (r i)) : Pi.single i x ∈ mask b v r := by
  apply single_mem_box
  simpa [hi] using hx

theorem mask_le (v : Finset I) (r : I → Block) {U : Submodule K (I → Labels b)}
    (le : ∀ i ∈ v, ∀ x ∈ blockSpace b (r i), Pi.single i x ∈ U) :
    mask b v r ≤ U := by
  intro x hx
  have eq : ∑ i, Pi.single i (x i) = x := LinearMap.sum_single_apply (fun _ => Labels b) x
  rw [← eq]
  refine U.sum_mem fun i _ => ?_
  have hi := hx i
  by_cases hv : i ∈ v
  · exact le i hv _ (by simpa [hv] using hi)
  · have z : x i = 0 := by simpa [hv] using hi
    simp [z]

theorem mask_nd (v : Finset I) (r : I → Block) :
    ((wordForm (binaryForm e A C h) I).restrict (mask b v r)).Nondegenerate := by
  have choice (S : Submodule K (Labels b)) (hs : S = ⊥ ∨ ∃ i, S = blockSpace b i) :
      ((binaryForm e A C h).restrict S).Nondegenerate := by
    rcases hs with rfl | ⟨i,rfl⟩
    · exact ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
    · exact binary_block e A C h _
  apply box_nd _ (binary_alt e A C h)
  intro i
  apply choice
  by_cases hi : i ∈ v
  · exact Or.inr ⟨_,if_pos hi⟩
  · exact Or.inl (if_neg hi)

theorem outside (v : Finset I) (r t : I → Block) :
    mask b vᶜ t ≤ (wordForm (binaryForm e A C h) I).orthogonal (mask b v r) := by
  unfold mask
  rw [box_perp]
  apply box_mono
  intro i
  by_cases hi : i ∈ v
  · simp [hi]
  · simp [hi,LinearMap.BilinForm.orthogonal_bot]

theorem opposite (v : Finset I) (c : I → Fin 2) :
    controls b v (c+1) ≤ (wordForm (binaryForm e A C h) I).orthogonal (controls b v c) := by
  unfold controls mask
  rw [box_perp]
  apply box_mono
  intro i
  by_cases hi : i ∈ v
  · simp only [hi,if_true]
    exact different e A C h _ _ (by simp)
  · simp [hi]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Located
/-! Embedding both sets of axes at one specified position of the word. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ} (e : Even b)
  (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

def locate (j : I) (k : Fin 2) (l : Fin 3) : Space b →ₗ[K] (I → Labels b) :=
  (LinearMap.single K (fun _ => Labels b) j).comp ((ctl k).comp (axis l))

theorem locate_pair (j : I) (k : Fin 2) (l r : Fin 3) (x y : Space b) :
    wordForm (binaryForm e A C h) I (locate j k l x) (locate j k r y) =
      if l = r then 0 else dot b x y := by
  simp only [locate,LinearMap.comp_apply,LinearMap.single_apply,word_single,Pi.single_eq_same,
    ctl_pair,physical_ctl,if_pos,axis_pair]
  have eq : dot b y x = dot b x y := dotProduct_comm y x
  simp only [eq,show r = l ↔ l = r from eq_comm]

def located (j : I) (k : Fin 2) : Axes (wordForm (binaryForm e A C h) I) b where
  Y l := locate j k l
  iso l x y := by rw [locate_pair,if_pos rfl]
  cross l r ne x y := by rw [locate_pair,if_neg ne]

def sites (j : I) : Site (wordForm (binaryForm e A C h) I) b where
  left := located e A C h j 0
  right := located e A C h j 1
  cross l r x y := by
    change wordForm _ I (Pi.single j (ctl 0 (axis l x))) (Pi.single j (ctl 1 (axis r y))) = 0
    rw [word_single,Pi.single_eq_same,ctl_pair,physical_ctl,if_neg (by decide),map_zero,LinearMap.zero_apply]

def displacement (i : Fin 6) : Space b →ₗ[K] Labels b :=
  ((ctl 0).comp (parities A C 0 i)) + ((ctl 1).comp (parities A C 1 i))

theorem displacement_eq (j : I) (i : Fin 6) (x : Space b) :
    ((sites e A C h j).X i + (sites e A C h j).T A C i) x =
      Pi.single j (displacement A C i x) := by
  simp [Site.X,Site.T,sites,located,Axes.label,Axes.rotate,locate,displacement,
    parities,secondAxis,Pi.single_add]

theorem physical_displacement (k : Fin 2) (i : Fin 6) (x : Space b) :
    physical (parities A C) k (displacement A C i x) =
      physical (parities A C) k (gph i x) := by
  fin_cases k <;> simp [displacement,physical_ctl,physical_gph]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Measured
/-! The measured parities lie in the two selected sets of controls. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I] {b : ℕ} (e : Even b)
  (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

theorem sites_separate : Site.separate (I:=I) (sites e A C h) := by
  intro j k ne s t
  rw [← Site.range_pair,← Site.range_pair]
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  change wordForm (binaryForm e A C h) I ((sites e A C h k).pair t x)
    ((sites e A C h j).pair s y) = 0
  simp only [Site.pair,Site.X,sites,located,locate,LinearMap.coprod_apply,
    LinearMap.comp_apply,LinearMap.single_apply,← Pi.single_add,word_single]
  simp [ne.symm]

theorem array_sub (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    Site.array (sites e A C h) v c s ≤ controls b v c := by
  apply Finset.sup_le
  intro j hj
  unfold Site.side
  by_cases hc : c j = 0
  · rw [if_pos hc]
    rintro _ ⟨x,rfl⟩
    apply at_site _ _ hj
    rw [hc]
    exact ctl_mem _ _
  · rw [if_neg hc]
    rintro _ ⟨x,rfl⟩
    apply at_site _ _ hj
    rw [show c j = 1 from by omega]
    exact ctl_mem _ _

omit [Fintype I] [DecidableEq I] in
theorem displacement_dim [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    {B : LinearMap.BilinForm K V} (F : I → Site B b) (v : Finset I) (s : I → Fin 6) :
    finrank K (Site.displacements F A C v s) ≤ v.card * b := by
  classical
  induction v using Finset.induction_on with
  | empty => rw [Site.displacements,Finset.sup_empty,finrank_bot]; simp
  | @insert j v hj ih =>
    have r := LinearMap.finrank_range_add_finrank_ker ((F j).X (s j) + (F j).T A C (s j))
    rw [space_dim] at r
    have dim := Submodule.finrank_sup_add_finrank_inf_eq ((F j).sum A C (s j))
      (Site.displacements F A C v s)
    rw [Site.displacements,sup_insert,card_insert_of_notMem hj,add_mul,one_mul]
    unfold Site.displacements at ih dim
    unfold Site.sum at ih dim ⊢
    omega

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Outside
/-! The orthogonal complement of the two controls at the graph sites. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ} (e : Even b)
  (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

def remote (v : Finset I) (c : I → Fin 2) :=
  (wordForm (binaryForm e A C h) I).orthogonal (controls b v c ⊔ controls b v (c+1))

theorem physical_off (v : Finset I) (c : I → Fin 2) (z : I → Labels b) :
    z ∈ (wordForm (binaryForm e A C h) I).orthogonal (controls b v c) ↔
      ∀ j ∈ v, physical (parities A C) (c j) (z j) = 0 := by
  constructor
  · intro hz j hj
    apply (symplectic_nd (decode b (2*b) rfl)).1
    intro u
    have q : Pi.single j (ctl (c j) u) ∈ controls b v c :=
      at_site _ _ hj (ctl_mem _ _)
    have r : wordForm (binaryForm e A C h) I (Pi.single j (ctl (c j) u)) z = 0 := hz _ q
    rw [word_single,ctl_pair] at r
    exact r
  · intro hf
    change controls b v c ≤ LinearMap.ker ((wordForm (binaryForm e A C h) I).flip z)
    apply mask_le
    intro j hj x hx
    change wordForm (binaryForm e A C h) I (Pi.single j x) z = 0
    rw [word_single,← ctl_eq (c j) hx,ctl_pair,hf j hj,map_zero,LinearMap.zero_apply]

theorem remote_mem (v : Finset I) (c : I → Fin 2) (z : I → Labels b) :
    z ∈ remote e A C h v c ↔ ∀ j ∈ v, ∀ k, physical (parities A C) k (z j) = 0 := by
  rw [remote,perp_sum,Submodule.mem_inf,physical_off,physical_off]
  constructor
  · rintro ⟨f,g⟩ j hj k
    rcases (show k = c j ∨ k = (c+1) j by
      simp only [Pi.add_apply,Pi.one_apply]
      generalize c j = a
      fin_cases a <;> fin_cases k <;> decide) with rfl | rfl
    · exact f j hj
    · exact g j hj
  · exact fun q => ⟨fun j hj => q j hj _,fun j hj => q j hj _⟩

theorem graphs_disjoint (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    Disjoint (graphs b v s) (remote e A C h v c) := by
  apply disjoint_iff_inf_le.mpr
  intro z hz
  have f := (remote_mem e A C h v c z).mp hz.2
  change z = 0
  funext j
  have mem := hz.1 j
  by_cases hj : j ∈ v
  · have u : z j ∈ blockSpace b (.inr (s j)) := by simpa [hj] using mem
    have a := f j hj 0
    rw [← gph_eq _ u,physical_gph] at a
    have ax : axis (firstAxis (s j)) ((z j).2 (s j)) = 0 := a
    have r := congrArg (decode b (2*b) rfl) ax
    rw [axis_apply,map_zero] at r
    have q : (z j).2 (s j) = 0 := by
      by_cases he : firstAxis (s j) = 1
      · simpa [he] using congrArg Prod.snd r
      · simpa [he] using congrArg Prod.fst r
    exact (gph_eq _ u).symm.trans (by rw [q,map_zero]; rfl)
  · simpa [hj] using mem

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.GraphSpan
/-! A graph and its displacement agree modulo the registers outside the controls. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ} (e : Even b)
  (A C : Auto (Space b)) (h : Fin 6 → Auto (Space b))

theorem graphs_span (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    graphs b v s ⊔ remote e A C h v c =
      Site.displacements (sites e A C h) A C v s ⊔ remote e A C h v c := by
  let W := Site.displacements (sites e A C h) A C v s
  let L := remote e A C h v c
  have diff (j : I) (x : Space b) :
      Pi.single j (gph (s j) x) - Pi.single j (displacement A C (s j) x) ∈ L := by
    rw [show L = remote e A C h v c from rfl,remote_mem]
    intro k _ u
    by_cases hk : k = j
    · subst k
      simp only [Pi.sub_apply,Pi.single_eq_same,map_sub,physical_displacement,sub_self]
    · simp [hk]
  have w (j : I) (hj : j ∈ v) (x : Space b) :
      Pi.single j (displacement A C (s j) x) ∈ W :=
    (show (sites e A C h j).sum A C (s j) ≤ W from Finset.le_sup
      (f:=fun k => (sites e A C h k).sum A C (s k)) hj)
      (show Pi.single j (displacement A C (s j) x) ∈ (sites e A C h j).sum A C (s j)
        from ⟨x,displacement_eq e A C h j (s j) x⟩)
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    apply mask_le
    intro j hj z hz
    rw [← gph_eq (s j) hz]
    exact Submodule.mem_sup.mpr ⟨_,w j hj (z.2 (s j)),_,diff j (z.2 (s j)),by abel⟩
  · refine sup_le ?_ le_sup_right
    apply Finset.sup_le
    intro j hj
    rintro _ ⟨x,rfl⟩
    rw [displacement_eq]
    have g : Pi.single j (gph (s j) x) ∈ graphs b v s :=
      at_site _ _ hj (gph_mem _ _)
    exact Submodule.mem_sup.mpr ⟨_,g,_,L.neg_mem (diff j x),by abel⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Comparison
/-!
# Comparing a joint reading to a retained register

The graph and its projection onto the controls have the same span
modulo their orthogonal complement. Submodularity therefore gives
the comparison in a single step.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy
open scoped Classical
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

omit [Fintype V] [DecidableEq V] in
theorem reverse_orth (alt : B.IsAlt) {S T : Submodule K V} (h : S ≤ B.orthogonal T) :
    T ≤ B.orthogonal S := fun _ ht _ hs => alt.isRefl _ _ (h hs _ ht)

theorem projected (alt : B.IsAlt) (nd : B.Nondegenerate)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (G W R S : Submodule K V)
    (ns : (B.restrict S).Nondegenerate) (w : W ≤ S) (comm : perpendicular B W W)
    (r : R ≤ B.orthogonal S) (disj : Disjoint G (B.orthogonal S))
    (eq : G ⊔ B.orthogonal S = W ⊔ B.orthogonal S) :
    P.entropy ρ W ≤ P.entropy ρ (G ⊔ R) - P.entropy ρ R + P.entropy ρ S := by
  let L := B.orthogonal S
  obtain ⟨hc,nl⟩ := complement alt nd S ns
  obtain ⟨_,m⟩ := resolve_history P W comm
  have below := m.monotone alt pure L (fun v hv _ hz => alt.isRefl _ _ (hv _ (w hz)))
    nl (hc.disjoint.mono_left w)
  have a := P.submodular ρ (G ⊔ R) (B.orthogonal S)
  rw [sup_assoc,sup_eq_right.mpr r,eq,sup_comm G R,sup_inf_assoc_of_le _ r,
    disj.eq_bot,sup_bot_eq,← P.duality alt nd S ns pure] at a
  unfold L at below
  rw [sup_comm R G] at a
  linarith only [below,a]

theorem compare_readings (alt : B.IsAlt) (nd : B.Nondegenerate)
    {ρ : DensityMatrix d} (pure : IsPure ρ) (G W R X Y U T : Submodule K V)
    (nu : (B.restrict U).Nondegenerate) (nt : (B.restrict T).Nondegenerate)
    (tu : T ≤ B.orthogonal U) (x : X ≤ U) (y : Y ≤ T)
    (w : W ≤ U ⊔ T) (comm : perpendicular B W W)
    (r : R ≤ B.orthogonal (U ⊔ T)) (disj : Disjoint G (B.orthogonal (U ⊔ T)))
    (eq : G ⊔ B.orthogonal (U ⊔ T) = W ⊔ B.orthogonal (U ⊔ T)) :
    (reading P ρ W + (reading P ρ X + reading P ρ Y - reading P ρ (X ⊔ Y))) / Real.log 2 ≤
      (finrank K W:ℝ)/2 + (P.entropy ρ (G ⊔ R) - P.entropy ρ R +
        P.entropy ρ U + P.entropy ρ T) := by
  have ut := (complement alt nd U nu).1.disjoint.mono_right tu
  have z := ut.mono x y
  have a := projected P alt nd pure G W R (U ⊔ T)
    (sum_nd alt nu nt (reverse_orth alt tu)) w comm r disj eq
  have m := P.measure_bound ρ X Y U T x y ut
  have rank := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [z.eq_bot,finrank_bot,add_zero] at rank
  have dim : (finrank K (X ⊔ Y : Submodule K V):ℝ) = finrank K X + (finrank K Y:ℝ) := by
    exact_mod_cast rank
  rw [add_div,sub_div,add_div]
  unfold reading
  unfold Paulis.entropy at *
  linarith only [dim,a,m]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Statistics
/-! Apply the two-system comparison to the concrete arrays. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Finset Module
open scoped Classical BigOperators
variable {I d : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
  {b : ℕ} {e : Even b} {A C : Auto (Space b)} {h : Fin 6 → Auto (Space b)}
  (P : Paulis (wordForm (binaryForm e A C h) I) d) {ρ : DensityMatrix d}

set_option maxHeartbeats 500000 in
theorem statistic_bound (pure : IsPure ρ) (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    Site.statistic (sites e A C h) A C P ρ v c s / Real.log 2 ≤
      (v.card:ℝ)*b/2 + (P.entropy ρ (graphs b v s ⊔ controls b vᶜ c) -
        P.entropy ρ (controls b vᶜ c) + P.entropy ρ (controls b v c) +
        P.entropy ρ (controls b v (c+1))) := by
  let F : I → _ := sites e A C h
  let B := wordForm (binaryForm e A C h) I
  have alt : B.IsAlt := word_alt _ (binary_alt e A C h)
  have nd : B.Nondegenerate := word_nd _ (binary_alt e A C h) (binary_nd e A C h)
  have a := array_sub e A C h v c s
  have t := array_sub e A C h v (c+1) s
  have w : Site.displacements F A C v s ≤ Site.history F v s :=
    Finset.sup_mono_fun fun j _ => (F j).sum_le A C _
  have incl : Site.history F v s ≤ controls b v c ⊔ controls b v (c+1) := by
    rw [← Site.arrays F v c s]
    exact sup_le_sup a t
  have comm := Site.commuting F alt (sites_separate e A C h) v s
  have r : controls b vᶜ c ≤ B.orthogonal (controls b v c ⊔ controls b v (c+1)) := by
    rw [perp_sum]
    exact le_inf (outside e A C h v _ _) (outside e A C h v _ _)
  have le := compare_readings P alt nd pure (graphs b v s) _ _ _ _ _ _
    (mask_nd e A C h v _) (mask_nd e A C h v _) (opposite e A C h v c) a t
    (w.trans incl) (fun x hx _ hy => comm x (w hx) (w hy)) r
    (graphs_disjoint e A C h v c s) (graphs_span e A C h v c s)
  rw [Site.arrays] at le
  refine le.trans (add_le_add ?_ le_rfl)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast displacement_dim A C F v s

theorem settings_mean (rank : rankCondition A C) (pure : IsPure ρ)
    (v : Finset I) (c : I → Fin 2) :
    (v.card:ℝ)*b/414 ≤
      (𝔼 s, P.entropy ρ (graphs b v s ⊔ controls b vᶜ c)) -
        P.entropy ρ (controls b vᶜ c) + P.entropy ρ (controls b v c) +
        P.entropy ρ (controls b v (c+1)) := by
  have lower := Site.chain (sites e A C h) A C P (word_alt _ (binary_alt e A C h)) rank
    (sites_separate e A C h) pure v c
  have upper := expect_le_expect (s:=univ) fun s _ => statistic_bound P pure v c s
  simp only [← expect_div,expect_add_distrib,expect_sub_distrib,Fintype.expect_const] at upper
  have low := div_le_div_of_nonneg_right lower Scalar.log_two_pos.le
  rw [← mul_assoc,mul_div_cancel_right₀ _ Scalar.log_two_pos.ne'] at low
  linarith only [low,upper]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.MaskAverage
/-!
# Averaging over the two choices of control and the graph mask

Averaging over the split exchanges the two control registers.
Complementing the mask then exchanges the two sets of sites.
-/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

theorem split_average (f : (I → Fin 2) → ℝ) :
    (𝔼 c, f (c+1)) = 𝔼 c, f c :=
  Fintype.expect_equiv (Equiv.addRight 1) _ f (fun _ => rfl)

theorem invert_average (f : Finset I → ℝ) :
    (𝔼 v, f vᶜ) = 𝔼 v, f v :=
  Fintype.expect_equiv (show Finset I ≃ Finset I from
    ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩) _ f (fun _ => rfl)

theorem mask_average (b : ℝ) (out ctrl : Finset I → (I → Fin 2) → ℝ)
    (score : ∀ (v : Finset I) c, (v.card:ℝ) * b / 414 ≤
      out v c - ctrl vᶜ c + ctrl v c + ctrl v (c+1))
    (weak : ∀ v c, ctrl vᶜ c + ctrl vᶜ (c+1) ≤ out v c + out v (c+1)) :
    (Fintype.card I:ℝ) * (b / 1656) ≤ 𝔼 v, 𝔼 c, out v c := by
  let O (v : Finset I) := 𝔼 c, out v c
  let D (v : Finset I) := 𝔼 c, ctrl v c
  have first (v : Finset I) : (v.card:ℝ) * b / 414 ≤ O v - D vᶜ + D v + D v := by
    have h := le_expect univ_nonempty fun c _ => score v c
    simp only [expect_add_distrib,expect_sub_distrib,split_average] at h
    exact h
  have second (v : Finset I) : D vᶜ ≤ O v := by
    have h := expect_le_expect (s:=univ) fun c _ => weak v c
    simp only [expect_add_distrib,split_average] at h
    unfold D O
    linarith only [h]
  have pair (v : Finset I) : (Fintype.card I:ℝ) * (b/1656) * 2 ≤ O v + O vᶜ := by
    have f := first vᶜ
    have s := second vᶜ
    rw [compl_compl] at f s
    rw [← card_add_card_compl v,Nat.cast_add]
    linarith only [f,s,first v,second v]
  have t := le_expect univ_nonempty fun v _ => pair v
  rw [expect_add_distrib,invert_average] at t
  change _ ≤ 𝔼 v, O v
  linarith only [t]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.MeanEntropy
/-! Mean entropy of the chosen Pauli subspaces on a pure state. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Finset
open scoped Classical BigOperators
variable {I d : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] [Nonempty d]
  {b : ℕ} {e : Even b} {A C : Auto (Space b)} {h : Fin 6 → Auto (Space b)}
  (P : Paulis (wordForm (binaryForm e A C h) I) d) {ρ : DensityMatrix d}

theorem switch_controls (pure : IsPure ρ) (v : Finset I) (c : I → Fin 2) (s : I → Fin 6) :
    P.entropy ρ (controls b vᶜ c) + P.entropy ρ (controls b vᶜ (c+1)) ≤
      P.entropy ρ (graphs b v s ⊔ controls b vᶜ c) +
      P.entropy ρ (graphs b v s ⊔ controls b vᶜ (c+1)) := by
  have alt := word_alt (I:=I) _ (binary_alt e A C h)
  have nd := word_nd (I:=I) _ (binary_alt e A C h) (binary_nd e A C h)
  exact P.weak alt nd _ _ _ (mask_nd e A C h v _) (mask_nd e A C h vᶜ _)
    (reverse_orth alt (outside e A C h v _ _)) (outside e A C h v _ _)
    (opposite e A C h vᶜ c) pure

theorem mean_entropy (rank : rankCondition A C) (pure : IsPure ρ) :
    (Fintype.card I:ℝ) * (b/1656:ℝ) ≤
      𝔼 v, 𝔼 c, 𝔼 s, P.entropy ρ (graphs b v s ⊔ controls b vᶜ c) := by
  apply mask_average (b:ℝ)
    (fun v c => 𝔼 s, P.entropy ρ (graphs b v s ⊔ controls b vᶜ c))
    (fun v c => P.entropy ρ (controls b v c)) (settings_mean P rank pure)
  intro v c
  rw [← expect_add_distrib]
  exact le_expect univ_nonempty fun s _ => switch_controls P pure v c s

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.ParallelMatrix
/-! One unitary implements every fixed word of retained factors. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels Finset
open scoped Classical Matrix Kronecker
variable {b n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d}
  (A : Factors P) (s : Fin n → Block)

def wordUnitary : Matrix (KeptWord b s × RestWord b s) (Fin n → d) ℂ :=
  Matrix.of fun u x => ∏ i, A.A (s i) (u.1 i,u.2 i) (x i)

theorem slice_word (k : RestWord b s) :
    sliceK (wordUnitary A s) k = (chosen A s).kraus k := rfl

theorem word_iso : (wordUnitary A s)ᴴ * wordUnitary A s = 1 := by
  have h := slice_observable (wordUnitary A s) 1
  rw [Matrix.one_kronecker_one,Matrix.mul_one] at h
  rw [← h]
  simp only [observable,Matrix.mul_one,slice_word]
  exact (chosen A s).complete

theorem word_onto : wordUnitary A s * (wordUnitary A s)ᴴ = 1 := by
  ext x y
  let f (i : Fin n) (z : d) :=
    A.A (s i) (x.1 i,x.2 i) z * star (A.A (s i) (y.1 i,y.2 i) z)
  have eq (i : Fin n) : ∑ z, f i z = if x.1 i = y.1 i ∧ x.2 i = y.2 i then 1 else 0 := by
    change (A.A (s i) * (A.A (s i))ᴴ) (x.1 i,x.2 i) (y.1 i,y.2 i) = _
    simp only [A.onto,Matrix.one_apply,Prod.mk.injEq]
  simp only [Matrix.mul_apply,wordUnitary,Matrix.of_apply,Matrix.conjTranspose_apply,
    star_prod,← prod_mul_distrib]
  change (∑ z : Fin n → d, ∏ i, f i (z i)) = _
  rw [← Fintype.prod_sum f]
  simp only [eq,Fintype.prod_ite_zero,prod_const_one,Matrix.one_apply,forall_and,
    ← funext_iff,Prod.ext_iff]

theorem pull_word_single (u v : KeptWord b s) :
    pull (wordUnitary A s) (Matrix.single u v 1) = wordMatrix (fun i =>
      pull (A.A (s i)) (Matrix.single (u i) (v i) 1)) := by
  have entry {e g D : Type} [Fintype e] [DecidableEq e] [Fintype g] [DecidableEq g]
      (T : Matrix (e × g) D ℂ) (x y : D) (u v : e) :
      pull T (Matrix.single u v 1) x y = ∑ z, star (T (u,z) x) * T (v,z) y := by
    change (Tᴴ * (Matrix.single u v (1:ℂ) ⊗ₖ (1:Matrix g g ℂ)) * T) x y = _
    rw [← slice_observable]
    simp only [observable,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,Matrix.conjTranspose_apply,
      Matrix.submatrix_apply,sliceK,id_eq]
    simp [mul_ite,ite_mul,ite_and]
  ext x y
  simp only [entry,wordUnitary,Matrix.of_apply,star_prod,← prod_mul_distrib,wordMatrix]
  exact (Fintype.prod_sum fun i z =>
    star (A.A (s i) (u i,z) (x i)) * A.A (s i) (v i,z) (y i)).symm

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.WordEntropy
/-! The joint entropy of the retained registers on any word of choices. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Classical Matrix
variable {V d I : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype I] [DecidableEq I]

theorem word_local {B : LinearMap.BilinForm K V} {P : Paulis B d}
    (alt : B.IsAlt) (nd : B.Nondegenerate) (S : I → Submodule K V)
    (X : I → Matrix d d ℂ) (h : ∀ i, X i ∈ localSpan P (S i)) :
    wordMatrix X ∈ localSpan (P.word I) (box S) := by
  let T := (wordForm B I).orthogonal (box S)
  have each (u : T) :
      (P.word I).W u.val * wordMatrix X * ((P.word I).W u.val)ᴴ = wordMatrix X := by
    have ht := u.property
    change u.val ∈ (wordForm B I).orthogonal (box S) at ht
    rw [box_perp] at ht
    have comm (i : I) : X i * P.W (u.val i) = P.W (u.val i) * X i :=
      central (h i) (⟨_,ht i⟩ : B.orthogonal (S i))
    have e : (P.word I).W u.val * wordMatrix X = wordMatrix X * (P.word I).W u.val := by
      change wordMatrix (fun i => P.W (u.val i)) * _ = _ * wordMatrix (fun i => P.W (u.val i))
      rw [word_mul,word_mul]
      simp only [comm]
    rw [e,Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,((P.word I).unit _).2,Matrix.mul_one]
  have eq : ((P.word I).average T).map (wordMatrix X) = wordMatrix X := by
    simp only [Paulis.average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
      Paulis.operators,each,← sum_smul]
    simp
  exact eq ▸ erased_mem (P:=P.word I) (word_alt B alt) (word_nd B alt nd) (box S) (wordMatrix X)

variable {b n : ℕ} {B : LinearMap.BilinForm K (Labels b)} {P : Paulis B d}
  (A : Factors P) (s : Fin n → Block)

def keptSpace (b : ℕ) (s : Fin n → Block) := box fun i => blockSpace b (s i)

theorem word_pull (alt : B.IsAlt) (nd : B.Nondegenerate) (X : Matrix (KeptWord b s) (KeptWord b s) ℂ) :
    pull (wordUnitary A s) X ∈ localSpan (P.word (Fin n)) (keptSpace b s) := by
  rw [Matrix.matrix_eq_sum_single X,map_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  have e : Matrix.single u v (X u v) = X u v • Matrix.single u v (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul,pull_word_single]
  exact Submodule.smul_mem _ _ (word_local alt nd (fun i => blockSpace b (s i)) _
    (fun i => A.localObs (s i) _))

omit [Nonempty d] in
theorem retained_word (ρ : DensityMatrix (Fin n → d)) :
    (retain (wordUnitary A s) (word_iso A s)).output ρ = (chosen A s).output ρ := by
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix,KrausChannel.output_matrix]
  rfl

theorem word_entropy (even : Even b) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (each : ∀ i, (B.restrict (blockSpace b i)).Nondegenerate)
    {ρ : DensityMatrix (Fin n → d)} (pure : IsPure ρ) :
    (P.word (Fin n)).entropy ρ (keptSpace b s) =
      ((chosen A s).output ρ).vonNeumann / Real.log 2 := by
  have ns : ((wordForm B (Fin n)).restrict (keptSpace b s)).Nondegenerate :=
    box_nd B alt _ (fun i => each (s i))
  have size : Fintype.card (keptSpace b s) = Fintype.card (KeptWord b s) ^ 2 := by
    rw [keptSpace,box_card,Fintype.card_pi,← prod_pow]
    simp only [block_size even,Kept,Fintype.card_fin]
  rw [(P.word _).duality (word_alt B alt) (word_nd B alt nd) _ ns pure,
    factor_entropy (wordUnitary A s) (word_iso A s) (word_alt B alt) (word_nd B alt nd) _ (word_onto A s) size
      (word_pull A s alt nd),retained_word]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BranchLaw
/-! Sampling a word of retained registers by uniform masks, splits and settings. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
open scoped Classical BigOperators
variable {n : ℕ}

abbrev Draw := Bool × Fin 2 × Fin 6

def draw (x : Draw) : Block := if x.1 then .inr x.2.2 else .inl x.2.1

def unpack (n : ℕ) :
    (Fin n → Draw) ≃ Finset (Fin n) × (Fin n → Fin 2) × (Fin n → Fin 6) where
  toFun x := ⟨univ.filter (fun i => (x i).1),fun i => (x i).2.1,fun i => (x i).2.2⟩
  invFun t i := (decide (i ∈ t.1), t.2.1 i,t.2.2 i)
  left_inv x := by funext i; simp
  right_inv t := by ext i <;> simp

theorem draw_count (a : Block) :
    (∑ x : Draw, if draw x = a then (1:ℝ) else 0) = 24 * law a := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool]
  cases a <;> norm_num [draw,law,sum_ite_irrel]
  all_goals simp

theorem word_count (a : Fin n → Block) :
    (∑ x : Fin n → Draw, if (draw ∘ x) = a then (1:ℝ) else 0) = 24^n * chance a := by
  let g (i : Fin n) (z : Draw) := if draw z = a i then (1:ℝ) else 0
  calc
    _ = ∑ x : Fin n → Draw, ∏ i, g i (x i) := by
      refine sum_congr rfl fun x _ => ?_
      simp [g,Fintype.prod_ite_zero,funext_iff]
    _ = _ := by
      rw [← Fintype.prod_sum g]
      simp only [g,draw_count,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,chance]

theorem draw_mean (f : (Fin n → Block) → ℝ) :
    (𝔼 x : Fin n → Draw, f (draw ∘ x)) = ∑ a, chance a * f a := by
  rw [Fintype.expect_eq_sum_div_card]
  have card : (Fintype.card (Fin n → Draw):ℝ) = 24^n := by
    norm_num [Draw,Fintype.card_fun]
  rw [card,div_eq_iff (by positivity)]
  calc
    _ = ∑ x : Fin n → Draw, ∑ a, (if (draw ∘ x) = a then (1:ℝ) else 0) * f a := by
      simp [ite_mul]
    _ = _ := by
      rw [sum_comm,sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_mul,word_count]
      ring

theorem branch_law (f : (Fin n → Block) → ℝ) :
    (𝔼 v, 𝔼 c, 𝔼 s, f (branchWord v c s)) = ∑ a, chance a * f a := by
  rw [← draw_mean]
  simp only [← expect_product',univ_product_univ]
  symm
  apply Fintype.expect_equiv (unpack n)
  intro x
  apply congrArg f
  funext i
  simp [branchWord,unpack,draw]

end EntanglementCost.Binary

end


