-- Prove2me | solution 1 for GlobalTheory.SchrFixFin.nonarch_finAdeles
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:17:24.214889+00:00
-- url     : https://prove2.me/submissions/9a3c9814-0a32-4c78-b4b5-44f6ed7e4e31

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_e9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupAddCharDotProductTrivialOnCompactStatement
import Definitions.hex_61.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SchrFixFin
variable {F : Type} [Field F] [NumberField F]
variable (F)
theorem nonarchAux_of_isInducing {G H : Type} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddGroup H] [TopologicalSpace H] [NonarchimedeanAddGroup H]
    (f : G →+ H) (hf : Topology.IsInducing f) : NonarchimedeanAddGroup G :=
  { (inferInstance : IsTopologicalAddGroup G) with
    is_nonarchimedean := fun U hU => by
      rw [hf.nhds_eq_comap, map_zero] at hU
      obtain ⟨U', hU', hsub⟩ := hU
      obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean U' hU'
      exact ⟨V.comap f hf.continuous, fun x hx => hsub (hV hx)⟩ }

theorem nonarchAux_valued {R : Type} [Ring R] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued R Γ₀] : NonarchimedeanAddGroup R :=
  { (inferInstance : IsTopologicalAddGroup R) with
    is_nonarchimedean := fun U hU => by
      obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
      exact ⟨⟨(hv.v.restrict).ltAddSubgroup γ, Valued.isOpen_ball R γ.1⟩, hγ⟩ }

theorem nonarchAux_pi {ι : Type} {G : ι → Type} [∀ i, AddGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, NonarchimedeanAddGroup (G i)] : NonarchimedeanAddGroup (∀ i, G i) :=
  { (inferInstance : IsTopologicalAddGroup (∀ i, G i)) with
    is_nonarchimedean := fun U hU => by
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨I, hI, t, ht, hsub⟩ := hU
      choose V hV using fun i => NonarchimedeanAddGroup.is_nonarchimedean (t i) (ht i)
      refine ⟨⟨AddSubgroup.pi I (fun i => (V i).toAddSubgroup), ?_⟩, ?_⟩
      · exact isOpen_set_pi hI (fun i _ => (V i).isOpen)
      · intro x hx
        apply hsub
        intro i hi
        exact hV i (hx i hi) }

theorem solution : NonarchimedeanAddGroup (FiniteAdeleRing (𝓞 F) F) := by
  have hopen : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      IsOpen ((v.adicCompletionIntegers F : ValuationSubring (v.adicCompletion F)) :
        Set (v.adicCompletion F)) := fun v => Valued.isOpen_valuationSubring _
  have : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      NonarchimedeanAddGroup (v.adicCompletion F) := fun v => nonarchAux_valued
  have : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      NonarchimedeanAddGroup (v.adicCompletionIntegers F) := fun v =>
    nonarchAux_of_isInducing (v.adicCompletionIntegers F).toSubring.toAddSubgroup.subtype
      Topology.IsInducing.subtypeVal
  have : NonarchimedeanAddGroup (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
      v.adicCompletionIntegers F) := nonarchAux_pi
  let f : (∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) →+
      FiniteAdeleRing (𝓞 F) F :=
    { toFun := RestrictedProduct.structureMap
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
        (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) =>
          (v.adicCompletionIntegers F : Set (v.adicCompletion F))) Filter.cofinite
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact NonarchimedeanAddGroup.nonarchimedean_of_emb f
    (RestrictedProduct.isOpenEmbedding_structureMap hopen)
