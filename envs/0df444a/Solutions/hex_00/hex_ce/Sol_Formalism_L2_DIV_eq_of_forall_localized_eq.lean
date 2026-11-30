-- Prove2me | solution 1 for Formalism.L2.DIV.eq_of_forall_localized_eq
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:11:02.197071+00:00
-- url     : https://prove2.me/submissions/bf423a6b-dbdb-4218-add8-6d65da0639d6

import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {W : Type} [AddCommGroup W] [Module (𝓞 K) W]
theorem _root_.solution {A B : Submodule (𝓞 K) W}
    (h : ∀ w : HeightOneSpectrum (𝓞 K), Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal B) : A = B  := by
  have key : ∀ (A B : Submodule (𝓞 K) W), (∀ w : HeightOneSpectrum (𝓞 K),
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A ≤ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal B) → A ≤ B := by
    intro A B h a ha
    let I : Ideal (𝓞 K) :=
      { carrier := {r | r • a ∈ B}
        add_mem' := fun {x y} hx hy => by
          show (x + y) • a ∈ B
          rw [add_smul]; exact B.add_mem hx hy
        zero_mem' := by
          show (0 : 𝓞 K) • a ∈ B
          rw [zero_smul]; exact B.zero_mem
        smul_mem' := fun c x hx => by
          show (c • x) • a ∈ B
          rw [smul_eq_mul, mul_smul]; exact B.smul_mem c hx }
    have htop : I = ⊤ := by
      by_contra hI
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
      have hM0 : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField K)
      let w : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, hM0⟩
      have haw : a ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal A := by
        refine ⟨1, ?_, by rw [one_smul]; exact ha⟩
        exact fun h1 => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      obtain ⟨s, hs, hsa⟩ := h w haw
      exact hs (hIM hsa)
    have h1 : (1 : 𝓞 K) ∈ I := by rw [htop]; exact Submodule.mem_top
    have h2 : (1 : 𝓞 K) • a ∈ B := h1
    rwa [one_smul] at h2
  exact le_antisymm (key A B (fun w => le_of_eq (h w))) (key B A (fun w => le_of_eq (h w).symm))

