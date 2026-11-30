-- Prove2me | Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- name    : Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:34:58.900965+00:00
-- url     : https://prove2.me/theorems/f13d16d1-b465-44d1-9750-cb3d667f45b0
-- title:
--   Projection Of Isotypic Decomposition
-- statement:
--   Definitions and structural lemmas for Projection Of Isotypic Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def nv (x : O) : ℕ := (IsDiscreteValuationRing.addVal O x).toNat
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G MvPolynomial
namespace Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
namespace Formalism.MainNotions.G.Joints
def derTriple {r : ℕ} (P : ℕ) (M rho l : Fin r → ℕ) : (Fin r → ℕ) × (Fin r → ℕ) × (Fin r → ℕ) :=
  (fun a => (rho a + P * l a - M a) % P, fun a => (rho a + P * l a - M a) / P, l)
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
def HomD {R : Type*} [CommRing R] {N n : ℕ} (de : Fin N → ℕ) (F : MvPolynomial (Fin N × Fin n) R) : Prop :=
  ∀ m ∈ F.support, ∀ i, multideg m i = de i
section Hom
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}
end Hom
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
section LGe
variable {B : Type*} [CommRing B]
def LGe (k : ℤ) (f : LaurentPolynomial B) : Prop := ∀ e ∈ f.coeff.support, k ≤ e
variable {σ : Type*}
def PGe (k : ℤ) (H : MvPolynomial σ (LaurentPolynomial B)) : Prop := ∀ m, LGe k (H.coeff m)
end LGe
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
section Abstract
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
structure DecSys (W : I → Submodule K V) (e : I → Module.End K V) : Prop where
  id_on : ∀ mu, ∀ x ∈ W mu, e mu x = x
  zero_on : ∀ mu nu, nu ≠ mu → ∀ x ∈ W nu, e mu x = 0
  cover : ∀ x, ∃ T : Finset I, x = ∑ mu ∈ T, e mu x
  mem : ∀ mu x, e mu x ∈ W mu
variable {W : I → Submodule K V} {e : I → Module.End K V}
theorem DecSys.e_e_ne (h : DecSys W e) {mu nu : I} (hne : nu ≠ mu) (x : V) : e mu (e nu x) = 0 :=
  h.zero_on mu nu hne _ (h.mem nu x)
theorem DecSys.zero_of_not_mem (h : DecSys W e) {x : V} {T : Finset I} (hT : x = ∑ mu ∈ T, e mu x) {mu : I}
    (hmu : mu ∉ T) : e mu x = 0 := by
  have h1 := congrArg (e mu) hT
  rw [map_sum] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun nu hnu => h.e_e_ne (fun hh : nu = mu => hmu (hh ▸ hnu)) x
theorem DecSys.cover_mono (h : DecSys W e) {x : V} {T T' : Finset I} (hT : x = ∑ mu ∈ T, e mu x) (hTT : T ⊆ T') :
    x = ∑ mu ∈ T', e mu x := by
  rw [← Finset.sum_subset hTT fun mu _ hmu => h.zero_of_not_mem hT hmu]
  exact hT
theorem DecSys.cover2 (h : DecSys W e) (x y : V) : ∃ T : Finset I, x = ∑ mu ∈ T, e mu x ∧ y = ∑ mu ∈ T, e mu y := by
  obtain ⟨T1, h1⟩ := h.cover x
  obtain ⟨T2, h2⟩ := h.cover y
  exact ⟨T1 ∪ T2, h.cover_mono h1 Finset.subset_union_left, h.cover_mono h2 Finset.subset_union_right⟩
def DecSys.projFun (h : DecSys W e) (Q : I → Prop) (x : V) : V :=
  ∑ mu ∈ (Classical.choose (h.cover x)).filter Q, e mu x
theorem DecSys.projFun_eq (h : DecSys W e) (Q : I → Prop) {x : V} {T : Finset I} (hT : x = ∑ mu ∈ T, e mu x) :
    h.projFun Q x = ∑ mu ∈ T.filter Q, e mu x := by
  have hT0 := Classical.choose_spec (h.cover x)
  unfold DecSys.projFun
  set T0 := Classical.choose (h.cover x)
  have a1 : ∑ mu ∈ T0.filter Q, e mu x = ∑ mu ∈ (T0 ∪ T).filter Q, e mu x := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left) fun mu hmu hn => ?_
    refine h.zero_of_not_mem hT0 fun hh => hn ?_
    exact Finset.mem_filter.2 ⟨hh, (Finset.mem_filter.1 hmu).2⟩
  have a2 : ∑ mu ∈ T.filter Q, e mu x = ∑ mu ∈ (T0 ∪ T).filter Q, e mu x := by
    refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right) fun mu hmu hn => ?_
    refine h.zero_of_not_mem hT fun hh => hn ?_
    exact Finset.mem_filter.2 ⟨hh, (Finset.mem_filter.1 hmu).2⟩
  rw [a1, a2]
def DecSys.projQ (h : DecSys W e) (Q : I → Prop) : Module.End K V where
  toFun := h.projFun Q
  map_add' x y := by
    obtain ⟨T, h1, h2⟩ := h.cover2 x y
    have h3 : x + y = ∑ mu ∈ T, e mu (x + y) := by
      simp only [map_add, Finset.sum_add_distrib]
      rw [← h1, ← h2]
    rw [h.projFun_eq Q h1, h.projFun_eq Q h2, h.projFun_eq Q h3]
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    obtain ⟨T, h1⟩ := h.cover x
    have h3 : c • x = ∑ mu ∈ T, e mu (c • x) := by
      simp only [map_smul, ← Finset.smul_sum]
      rw [← h1]
    rw [h.projFun_eq Q h1, h.projFun_eq Q h3]
    simp only [map_smul, ← Finset.smul_sum, RingHom.id_apply]
end Abstract
section Iso
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end Iso
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
section PolProj
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
def polProj (K : Type*) [Field K] {ι : Type*} {r : ℕ} (d : ι → ℕ) : Module.End K (MvPolynomial (ι × Fin r) K) :=
  (basisMonomials (ι × Fin r) K).constr K fun m => if (∀ i, multideg m i = d i) then monomial m 1 else 0
end PolProj
section Fock
variable {K : Type*} [Field K] {σ : Type*}
end Fock
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
def PolIsoDecompB : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι),
    ∃ e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K),
      (∀ mu, IsIsoProj (glOps K r LL S) mu (e mu)) ∧
      ∀ G : MvPolynomial (ι × Fin r) K, ∃ T : Finset (Fin r → ℤ),
        G = ∑ mu ∈ T, e mu G ∧ ∀ mu, e mu G ∈ isoSub (glOps K r LL S) mu
section
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r] (LL : Letters ι) (S : Set ι)
variable {e : (Fin r → ℤ) → Module.End K (MvPolynomial (ι × Fin r) K)}
end
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def GLRel (E : GLOps n K V) : Prop :=
  ∀ a b c d, E a b * E c d - E c d * E a b = (if b = c then E a d else 0) - (if d = a then E c b else 0)
def Stab (E : GLOps n K V) (W : Submodule K V) : Prop := ∀ a b, ∀ x ∈ W, E a b x ∈ W
def htW (mu : Fin n → ℤ) : ℤ := ∑ a : Fin n, ((n : ℤ) - (a.val : ℤ)) * mu a
def genSub (E : GLOps n K V) (v : V) : Submodule K V := Submodule.span K {x | ∃ u ∈ Umon E, x = u v}
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
section IsoW
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end IsoW
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
section IsoW2
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end IsoW2
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def isoH_lowMon (E : GLOps n K V) : Submonoid (Module.End K V) :=
  Submonoid.closure {F | ∃ c d : Fin n, d ≤ c ∧ F = E c d}
def isoH_Z (E : GLOps n K V) (v : V) : Submodule K V :=
  Submodule.span K {x | ∃ u ∈ isoH_lowMon E, x = u v}
def isoH_Y (E : GLOps n K V) (lam : Fin n → ℤ) (v : V) : Submodule K V :=
  Submodule.span K {v} ⊔ ⨆ (mu : Fin n → ℤ) (_ : htW mu < htW lam), weightSp E mu
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
section CR
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]
def crRes (E : GLOps n K V) (P : Submodule K V) (hP : Stab E P) : GLOps n K P :=
  fun a b => (E a b).restrict (hP a b)
end CR
end Formalism.MainNotions.G.Joints
end
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
namespace Formalism.MainNotions.G.Joints
section IsoPol
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}
def isoPolDer (K : Type) [Field K] {ι : Type} [Fintype ι] {r : ℕ} (LL : Letters ι) (S : Set ι) (a b : Fin r) :
    Derivation K (MvPolynomial (ι × Fin r) K) (MvPolynomial (ι × Fin r) K) :=
  ∑ l : ι, if l ∈ S then
      (if LL.vec l then (X (l, a) : MvPolynomial (ι × Fin r) K) • pderiv (l, b)
       else -((X (l, b) : MvPolynomial (ι × Fin r) K) • pderiv (l, a)))
    else 0
theorem isoPol_finite_set (d : ι → ℕ) : Set.Finite {m : ι × Fin r →₀ ℕ | ∀ i, multideg m i = d i} := by
  refine Set.Finite.subset (Set.finite_Icc (0 : ι × Fin r →₀ ℕ) (Finsupp.equivFunOnFinite.symm fun v => d v.1)) ?_
  intro m hm
  refine ⟨fun v => Nat.zero_le _, fun v => ?_⟩
  have h1 : m v ≤ multideg m v.1 := by
    unfold multideg
    exact Finset.single_le_sum (f := fun c => m (v.1, c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)
  have h2 : multideg m v.1 = d v.1 := hm v.1
  simpa [h2] using h1
instance isoPol_finDim (d : ι → ℕ) : FiniteDimensional K (Pol K r d) := by
  have : Finite ↥{m : ι × Fin r →₀ ℕ | ∀ i, multideg m i = d i} := (isoPol_finite_set d).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K {m : ι × Fin r →₀ ℕ | ∀ i, multideg m i = d i})
end IsoPol
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
end Formalism.MainNotions.G.Joints
end
noncomputable section
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints
section
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
def isoSet (Om : Set (Fin n → ℤ)) (P : Submodule K V) : Set V :=
  {x | ∃ nu ∈ Om, ∃ v ∈ P, IsHWV E nu v ∧ ∃ u ∈ Umon E, x = u v}
end
section Main
variable {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
end Main
end Formalism.MainNotions.G.Joints
end


