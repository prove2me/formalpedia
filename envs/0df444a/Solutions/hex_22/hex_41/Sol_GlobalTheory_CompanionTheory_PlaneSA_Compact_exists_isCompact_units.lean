-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Compact.exists_isCompact_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:30:17.04052+00:00
-- url     : https://prove2.me/submissions/105635a9-2bb3-4210-97f7-12783cad21d1

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
import Definitions.hex_61.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionClassNumberFinite
import Theorems.hex_36.hex_3f.Thm_GlobalTheory_CompanionTheory_PlaneSA_Compact_exists_compact_transport
import Theorems.hex_aa.hex_e0.Thm_GlobalTheory_CompanionTheory_PlaneSA_Compact_continuousSMul_q
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Compact
namespace GlobalTheory.CompanionTheory.PlaneSA.Compact
theorem _root_.solution :
    ∀ {F : Type} [Field F] [NumberField F] (d β : F), (∀ x : Q d β F, qn x = 0 → x = 0) →
  ∃ C : Set (Q d β (AF F))ˣ, IsCompact C ∧ ∀ y : (Q d β (AF F))ˣ, ∃ c ∈ C, ∃ δ : (Q d β F)ˣ, ∃ z : (AF F)ˣ,
    y = c * Units.map (rat (R := AF F) : Q d β F →+* Q d β (AF F)).toMonoidHom δ *
      Units.map (algebraMap (AF F) (Q d β (AF F))).toMonoidHom z := by
  intro F _ _ d β h
  letI : DivisionRing (Q d β F) := divRing h
  haveI : ContinuousSMul (AF F) (Q d β (AF F)) := continuousSMul_q
  obtain ⟨C, hC, hdec⟩ := exists_compact_transport (K := F) (D := Q d β F) (B := Q d β (AF F)) phiEquiv
  refine ⟨C, hC, fun y => ?_⟩
  obtain ⟨c, hc, δ, z, e⟩ := hdec y
  refine ⟨c, hc, δ, z, ?_⟩
  have h1 : Units.map (phiEquiv (d := d) (β := β) (R := AF F) : AF F ⊗[F] Q d β F →* Q d β (AF F))
      (GroundTheory.Automorphic.Anisotropic.rationalUnits F (Q d β F) δ) =
      Units.map (rat (R := AF F) : Q d β F →+* Q d β (AF F)).toMonoidHom δ := by
    refine Units.ext ?_
    change phi (d := d) (β := β) (R := AF F) ((1 : AF F) ⊗ₜ[F] (δ : Q d β F)) = rat (δ : Q d β F)
    rw [phi_tmul, map_one, one_mul]
  have h2 : Units.map (phiEquiv (d := d) (β := β) (R := AF F) : AF F ⊗[F] Q d β F →* Q d β (AF F))
      (GroundTheory.Automorphic.Anisotropic.scalarUnits F (Q d β F) z) =
      Units.map (algebraMap (AF F) (Q d β (AF F))).toMonoidHom z :=
    Units.ext ((phiEquiv (d := d) (β := β) (R := AF F)).commutes (z : AF F))
  rw [e, h1, h2]
end GlobalTheory.CompanionTheory.PlaneSA.Compact
