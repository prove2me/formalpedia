-- Prove2me | solution 1 for MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_connected
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:57:25.122883+00:00
-- url     : https://prove2.me/submissions/5830f999-13ae-4bca-bb96-1e6495c2ba4c

import Definitions.hex_25.hex_f8.Def_MarkovScatteringCharged_ChargedSpectrumConnected

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem solution (F : Frame P) (H : Frame Q) (offset scale : ℝ)
    (hs : 0 < scale) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
      ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
        connectedCoefficient n v T Q ρ offset scale (H.siteSource source) =
          connectedCoefficient n v T P π offset scale (F.siteSource source) := by
  let X := physicalProbeDatum (commonPhysicalEnergy (F.mass offset scale) offset)
  have reg (b c : A) : probeWeight (F.mass offset scale) X b c ≠ 0 :=
    physicalProbeWeight_ne_zero _ _ _ _ (commonPhysicalEnergy_pos _ _)
      (mass_le_commonPhysicalEnergy _ _ _) (mass_le_commonPhysicalEnergy _ _ _) (hpos c)
  have eqRead (a b c : A) :
      SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a =
        SpeciesTree.observe (H.speciesData offset scale X (H.neutralPreparation b c)) Finset.univ 0 a := by
    have h := congrFun (congrFun (congrFun readings a) b) c
    simpa only [Frame.physicalRead, ← mass, X] using h
  obtain ⟨E,hk,hw,hmode⟩ := walk_from_neutral_probes F H hs.ne' mass X reg eqRead π ρ hF hH
  refine ⟨E,hk,hw,?_⟩
  intro n v T source
  have hsrc : H.siteSource source = fun i (x : B × A) => F.siteSource source i (x.1,E x.2) := by
    funext i x
    simp only [Frame.siteSource,mulVec,dotProduct,hmode]
  rw [hsrc,connectedCoefficient_relabel n v T E hk hw]
