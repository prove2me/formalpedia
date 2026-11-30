-- Prove2me | solution 1 for DensityHalesJewett.endpointFamily_intersection_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:04:23.008419+00:00
-- url     : https://prove2.me/submissions/b77c8b84-59c4-47ee-ac06-f666892b1cbf

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_c7.hex_fc.Thm_DensityHalesJewett_restrictedParameterWords_eq_map
public import Theorems.hex_8d.hex_9c.Thm_DensityHalesJewett_Subspace_card_line
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_5a.hex_5d.Thm_P2M_DensityHalesJewett_Parameters___pos_23b606dc2fe4
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber


section
@[expose] public section
open Finset
open Combinatorics
open scoped BigOperators
namespace DensityHalesJewett
private lemma lineEndpoint_injective {k m : ℕ} :
    Function.Injective (lineEndpoint : Combinatorics.Line (Fin k) (Fin m) →
      (Fin m → Fin (k + 1))) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ hll
  congr
  funext c
  have hc := congrFun hll c
  cases hfc : f c <;> cases hgc : g c <;>
    simp_all [lineEndpoint, Fin.castSucc_ne_last, eq_comm (a := Fin.last k)]
end DensityHalesJewett
end
end

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k m n : ℕ} (hk : 2 ≤ k)
    [Fintype (Combinatorics.Line (Fin k) (Fin m))]
    {δ : ℝ} (hδ₀ : 0 < δ)
    (A : Finset (Fin n → Fin (k + 1)))
    (V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n))
    (hrestricted : ((restrictedParameterWords k m).dens : ℝ) ≤ 1 / 2)
    (hlines : Parameters.θ k δ / 2 ≤
      ((Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A).dens : ℝ)) :
    Parameters.θ k δ / 4 ≤
      ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
  classical
  let good := Finset.univ.filter fun l : Combinatorics.Line (Fin k) (Fin m) ↦
    ∀ a, V (Fin.castSucc ∘ l a) ∈ A
  let endpointEmbedding :
      Combinatorics.Line (Fin k) (Fin m) ↪ (Fin m → Fin (k + 1)) :=
    ⟨lineEndpoint, lineEndpoint_injective⟩
  have hsubset :
      good.map endpointEmbedding ⊆ IsInsensitive.intersection (endpointFamily A V) := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hx
    apply IsInsensitive.mem_intersection.mpr
    intro i
    simp only [endpointFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgood :
        ∀ a, V (Fin.castSucc ∘ l a) ∈ A := by
      simpa only [good, Finset.mem_filter, Finset.mem_univ, true_and] using hl
    have heval :
        replaceLastLetter i (lineEndpoint l) = Fin.castSucc ∘ l i := by
      funext c
      cases hc : l.idxFun c with
      | none =>
          simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc]
      | some a =>
          simp [lineEndpoint, replaceLastLetter, Combinatorics.Line.coe_apply, hc,
            Fin.castSucc_ne_last]
    change V (replaceLastLetter i (lineEndpoint l)) ∈ A
    rw [heval]
    exact hgood i
  have hmono :
      ((good.map endpointEmbedding).dens : ℝ) ≤
        ((IsInsensitive.intersection (endpointFamily A V)).dens : ℝ) := by
    exact_mod_cast Finset.dens_le_dens hsubset
  refine (le_trans ?_ hmono)
  have hgood :
      Parameters.θ k δ / 2 ≤ (good.dens : ℝ) := by
    simpa only [good] using hlines
  have hlinepos :
      0 < (Fintype.card (Combinatorics.Line (Fin k) (Fin m)) : ℝ) := by
    have hgoodpos : 0 < (good.dens : ℝ) :=
      (div_pos (Parameters.θ_pos hk hδ₀) (by norm_num)).trans_le hgood
    have hgne : good.Nonempty := Finset.dens_pos.mp (by exact_mod_cast hgoodpos)
    let : Nonempty (Combinatorics.Line (Fin k) (Fin m)) := ⟨hgne.choose⟩
    exact_mod_cast Fintype.card_pos
  rw [Finset.nnratCast_dens, Finset.card_map]
  rw [Finset.nnratCast_dens] at hgood hrestricted
  have hlinecard :
      (Fintype.card (Combinatorics.Line (Fin k) (Fin m)) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m := by
    rw [Subspace.card_line k m (by omega), Nat.cast_sub]
    · simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    · exact Nat.pow_le_pow_left (Nat.le_succ k) m
  have hwordcard :
      (Fintype.card (Fin m → Fin (k + 1)) : ℝ) =
        ((k + 1 : ℕ) : ℝ) ^ m := by
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.cast_pow]
  have hrestrictedcard :
      (restrictedParameterWords k m).card = k ^ m := by
    rw [restrictedParameterWords_eq_map, Finset.card_map, Finset.card_univ,
      Fintype.card_pi_const, Fintype.card_fin]
  rw [hlinecard] at hgood hlinepos
  rw [hwordcard] at ⊢
  rw [hrestrictedcard, Nat.cast_pow, hwordcard] at hrestricted
  have hwordpos : 0 < ((k + 1 : ℕ) : ℝ) ^ m := by positivity
  have hhalf :
      ((k + 1 : ℕ) : ℝ) ^ m / 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ m - (k : ℝ) ^ m := by
    apply (div_le_iff₀ hwordpos).mp at hrestricted
    nlinarith
  rw [le_div_iff₀ hlinepos] at hgood
  rw [le_div_iff₀ hwordpos]
  nlinarith [hhalf, hgood, Parameters.θ_pos hk hδ₀]
end DensityHalesJewett
