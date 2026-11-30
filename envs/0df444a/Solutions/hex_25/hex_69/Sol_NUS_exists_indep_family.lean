-- Prove2me | solution 1 for NUS.exists_indep_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:26.346519+00:00
-- url     : https://prove2.me/submissions/03b07ae2-914b-4f27-9ed0-7dec01e1c03e

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} (g : ι → V) (d : ℕ)
    (hd : d ≤ Module.finrank F (Submodule.span F (Set.range g))) :
    ∃ t : Fin d → ι, LinearIndependent F (fun j => g (t j)) := by
  classical
  obtain ⟨sb, hsub, hspan, hli⟩ := exists_linearIndependent F (Set.range g)
  have hfin : sb.Finite := hli.setFinite
  haveI := hfin.fintype
  have hcard : d ≤ Fintype.card sb := by
    have h1 : Module.finrank F (Submodule.span F sb) = sb.toFinset.card :=
      finrank_span_set_eq_card hli
    rw [hspan] at h1
    rw [Set.toFinset_card] at h1
    omega
  let emb : Fin d ↪ sb :=
    (Fin.castLEEmb hcard).trans (Fintype.equivFin sb).symm.toEmbedding
  have hsel : ∀ x : sb, ∃ i : ι, g i = (x : V) := fun x => hsub x.2
  choose sel hsel using hsel
  refine ⟨fun j => sel (emb j), ?_⟩
  have hfun : (fun j => g (sel (emb j))) = (fun x : sb => (x : V)) ∘ emb := by
    funext j
    simp [hsel]
  rw [hfun]
  exact hli.comp emb emb.injective
end NUS
