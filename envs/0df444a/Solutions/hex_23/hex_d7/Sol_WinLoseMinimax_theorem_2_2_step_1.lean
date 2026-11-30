-- Prove2me | solution 1 for WinLoseMinimax.theorem_2_2_step_1
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T18:24:33.265956+00:00
-- url     : https://prove2.me/submissions/1ae54c96-3b16-404c-9f21-19407a23d628

import Definitions.hex_64.hex_14.Def_WinLoseMinimax_Families
import Definitions.hex_77.hex_dd.Def_WinLoseMinimax_Game
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order


open scoped ENNReal
namespace WinLoseMinimax

universe u v

/-- **Proof of Theorem 2.2, Step 1: `B¹_down(G)` is closed.** Holzman, arXiv:2310.19314v1, proof
of Theorem 2.2, Step 1, p.6: let `G = (S, T, π)` be a countable game such that `B¹_down(G)` is
ascending-union closed. Viewing each subset of `T` as its characteristic function in `{0, 1}^T`
(`{0,1}` discrete, product topology), `B¹_down(G)` is a closed subset of `{0, 1}^T`, hence is
itself a compact metric space.

**Formalization Note.** "Countable game" (Definition 1.1, `|S| = |T| = ℵ₀`) is
`[Countable S] [Infinite S] [Countable T] [Infinite T]`. `{0, 1}^T` is `T → Bool` with the
product (`Pi`) topology of the discrete `Bool`; the paper identifies `T` with `ℕ`, which does not
change this space up to homeomorphism. A function `z` corresponds to the set `{t | z t = true}`.
"Compact metric space" is `IsCompact` of the set plus metrizability of the subspace. -/
theorem _root_.solution {S : Type u} {T : Type v} [Countable S] [Infinite S]
    [Countable T] [Infinite T] (π : S → T → Bool)
    (hAUC : AscendingUnionClosed (B1down π)) :
    IsClosed {z : T → Bool | {t | z t = true} ∈ B1down π} ∧
      IsCompact {z : T → Bool | {t | z t = true} ∈ B1down π} ∧
      TopologicalSpace.MetrizableSpace {z : T → Bool // {t | z t = true} ∈ B1down π} := by
  classical
  let C : Set (T → Bool) := {z | {t | z t = true} ∈ B1down π}
  suffices hC : IsClosed C by
    letI : Encodable T := Classical.choice (nonempty_encodable T)
    let B (b : Bool) : ℕ := if b then 1 else 0
    have hB : Function.Injective B := by intro u v h; cases u <;> cases v <;> simp_all [B]
    letI : TopologicalSpace.MetrizableSpace (T → Bool) :=
      Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
        (Y := fun _ : T => ℕ) (fun (t : T) (z : T → Bool) => B (z t))
        (fun t => (continuous_of_discreteTopology : Continuous B).comp (continuous_apply t))
        (fun x y hxy => by
          by_contra! h
          apply hxy
          funext t
          exact hB (h t))
    exact ⟨hC,hC.isCompact,TopologicalSpace.MetrizableSpace.subtype C⟩
  apply isClosed_of_closure_subset
  intro z hz
  let A : Set T := {t | z t = true}
  change A ∈ B1down π
  have hfinite (F : Set T) (hF : F.Finite) (hs : F ⊆ A) : F ∈ B1down π := by
    let U : Set (T → Bool) := ⋂ t ∈ F, {y | y t = true}
    have hU : IsOpen U := hF.isOpen_biInter (fun t ht =>
      (by
        have hc : Continuous (fun y : T → Bool => y t) := continuous_apply t
        simpa only [Set.preimage,Set.mem_singleton_iff] using
          (isOpen_discrete ({true} : Set Bool)).preimage hc))
    have hZ : z ∈ U := by simpa [U,A] using (fun (t : T) (ht : t ∈ F) => hs ht)
    obtain ⟨y,hy,hC⟩ := mem_closure_iff.mp hz U hU hZ
    obtain ⟨s,hs⟩ := (show {t | y t = true} ∈ B1down π from hC)
    refine ⟨s,fun t ht => hs ?_⟩
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hy t) ht
  by_cases hA : A.Finite
  · exact hfinite A hA Set.Subset.rfl
  haveI : Infinite A := Set.infinite_coe_iff.mpr (show A.Infinite from hA)
  let e : ℕ ≃ A := Classical.choice inferInstance
  let F (n : ℕ) : Set T := (fun k : ℕ => (e k).1) '' Set.Iio n
  have hf : Function.Injective (fun k : ℕ => (e k).1) :=
    fun i j hij => e.injective (Subtype.ext hij)
  have hm : ∀ n, F n ∈ B1down π := fun n =>
    hfinite _ ((Set.finite_Iio n).image _) (by rintro _ ⟨i,_,rfl⟩; exact (e i).2)
  have hmono : StrictMono F := by
    intro i j hij
    apply lt_of_le_of_ne
    · exact Set.image_mono (Set.Iio_subset_Iio hij.le)
    · intro h
      have hi : (e i).1 ∈ F j := ⟨i,hij,rfl⟩
      rw [← h] at hi
      obtain ⟨k,hk,he⟩ := hi
      exact (ne_of_lt hk) (hf he)
  have hu : (⋃ i, F i) = A := by
    ext t
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,j,_,rfl⟩
      exact (e j).2
    · intro ht
      obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
      exact ⟨i+1,i,Nat.lt_succ_self i,congrArg Subtype.val hi⟩
  rw [← hu]
  exact hAUC _ hm hmono


end WinLoseMinimax
