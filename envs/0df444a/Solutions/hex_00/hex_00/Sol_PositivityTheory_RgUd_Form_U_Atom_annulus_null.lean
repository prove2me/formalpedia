-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.annulus_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:24.087661+00:00
-- url     : https://prove2.me/submissions/5d1dfa4d-369c-4953-9e91-16c4e57d12d9

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_df.hex_f1.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_ker
import Theorems.hex_98.hex_6b.Thm_PositivityTheory_RgUd_Form_U_Atom_null_nbhd
import Theorems.hex_14.hex_79.Thm_PositivityTheory_RgUd_Form_U_Atom_decomp
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_7b.hex_08.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_avg
import Theorems.hex_05.hex_39.Thm_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg
import Theorems.hex_3a.hex_1a.Thm_PositivityTheory_RgUd_Form_U_Atom_isCompact_sup
import Theorems.hex_d9.hex_f3.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_ann


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {A₀ : AddSubgroup (Fin (m + 1) → k)} {B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hA₀ : IsLat A₀)
    (hd : IsDens ψ h π A₀ B B') (hB'0 : ∀ v, B' v v = 0) (Ξ : AddSubgroup (Fin (m + 1) → k)) (hΞ : IsLat Ξ) (v : V)
    (hv : ∀ t, (∀ ξ ∈ Ξ, ψ (ξ ⬝ᵥ t) = 1) → π (colEl k m N h t) v = v) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) (ξ : Fin (m + 1) → k) (hξΞ : ξ ∈ Ξ) (hξA : ξ ∉ annSub k ψ A) :
    avg ψ h π ξ A v ∈ LinearMap.ker B := by
  classical
  have hN : ∀ η : Fin (m + 1) → k, ∃ As : AddSubgroup (Fin (m + 1) → k), IsLat As ∧
      (η ≠ 0 → ∀ A', IsLat A' → As ≤ A' → avg ψ h π η A' v ∈ LinearMap.ker B) := by
    intro η
    by_cases hη : η = 0
    · exact ⟨A, hA, fun h' => absurd hη h'⟩
    · obtain ⟨As, h1, h2⟩ := null_nbhd hψ hπ hpsd hB hA₀ hd hB'0 v η hη
      exact ⟨As, h1, fun _ => h2⟩
  choose As hAsL hAsN using hN
  have hannO : IsOpen (annSub k ψ A : Set (Fin (m + 1) → k)) := isOpen_ann ψ hψ (m + 1) A hA.1
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Fin (m + 1) → k), K = (Ξ : Set (Fin (m + 1) → k)) \ (annSub k ψ A : Set (Fin (m + 1) → k)) :=
    ⟨_, rfl⟩
  have hK : IsCompact K := hKdef ▸ hΞ.1.diff hannO
  let U : (Fin (m + 1) → k) → Set (Fin (m + 1) → k) := fun η => {ζ | ζ - η ∈ annSub k ψ (As η)}
  have hUo : ∀ η, IsOpen (U η) := fun η =>
    (isOpen_ann ψ hψ (m + 1) (As η) (hAsL η).1).preimage (continuous_id.sub continuous_const)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun η : K => U η.1) (fun η => hUo η.1)
    (fun ζ hζ => Set.mem_iUnion.2 ⟨⟨ζ, hζ⟩, show ζ - ζ ∈ annSub k ψ (As ζ) by rw [sub_self]; exact zero_mem _⟩)
  have hsupc : IsCompact ((F.sup (fun η => As η.1) : AddSubgroup (Fin (m + 1) → k)) : Set (Fin (m + 1) → k)) := by
    refine Finset.sup_induction (p := fun S : AddSubgroup (Fin (m + 1) → k) => IsCompact (S : Set (Fin (m + 1) → k)))
      ?_ ?_ ?_
    · rw [AddSubgroup.coe_bot]
      exact isCompact_singleton
    · intro a ha b hb
      exact isCompact_sup a b ha hb
    · intro η _
      exact (hAsL η.1).1
  have hA'' : IsLat (A ⊔ F.sup (fun η => As η.1)) :=
    ⟨isCompact_sup _ _ hA.1 hsupc, AddSubgroup.isOpen_mono le_sup_left hA.2⟩
  have hx : ∀ t, (∀ ξ' ∈ Ξ, ψ (ξ' ⬝ᵥ t) = 1) → π (colEl k m N h t) (avg ψ h π ξ A v) = avg ψ h π ξ A v :=
    fun t ht => by rw [colEl_comm_avg h π ψ hψ hπ ξ hA t v, hv t ht]
  obtain ⟨R, c, hR, -, hdec⟩ := decomp hψ hπ hpsd hB Ξ hΞ _ hx hA''
  rw [hdec]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun η hη => ?_)
  rw [avg_avg h π ψ hψ hπ ξ η hA hA'' le_sup_left v]
  split_ifs with hc
  swap
  · exact Submodule.zero_mem _
  have hηK : η ∈ K := by
    rw [hKdef]
    exact ⟨hR η hη, fun hηA => hξA (fun a ha => by rw [← hc a ha]; exact hηA a ha)⟩
  have hmem := hF hηK
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨i, hiF, hi⟩ := hmem
  have hi0 : i.1 ≠ 0 := by
    intro h0
    have hiK : i.1 ∈ (Ξ : Set (Fin (m + 1) → k)) \ (annSub k ψ A : Set (Fin (m + 1) → k)) := hKdef ▸ i.2
    exact hiK.2 (by rw [h0]; exact zero_mem _)
  have hle : As i.1 ≤ A ⊔ F.sup (fun η => As η.1) :=
    le_sup_of_le_right (Finset.le_sup (f := fun η => As η.1) hiF)
  have e := avg_avg h π ψ hψ hπ i.1 η (hAsL i.1) hA'' hle v
  rw [if_pos (fun a ha => ?_)] at e
  · rw [← e]
    exact avg_ker hψ hπ hpsd hB η hA'' (hAsN i.1 hi0 (As i.1) (hAsL i.1) le_rfl)
  · have := hi a ha
    rw [sub_dotProduct, AddChar.map_sub_eq_div, div_eq_one] at this
    exact this
end PositivityTheory.RgUd.Form.U.Atom
