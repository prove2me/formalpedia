-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Glob.oneCochainFun_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:44:18.562136+00:00
-- url     : https://prove2.me/submissions/c8a3d56c-526c-43db-bc08-ba028d840fe7

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_dLocallyConstant_hom_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Glob
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
namespace GlobalTheory.CompanionTheory.Glob
theorem _root_.solution {k G : Type} [CommRing k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Rep.{0} k G) [IsDiscreteRep A] (c : locallyConstantCochains A 1)
    (hc : (dLocallyConstant A 1).hom c = 0) (g h : G) :
    oneCochainFun A c (g * h) = oneCochainFun A c g + A.ρ g (oneCochainFun A c h) := by
  have key : A.ρ g ((c : (Fin 1 → G) → A) (fun i => ![g, h] i.succ)) +
      ∑ j : Fin 2, (-1 : k) ^ ((j : ℕ) + 1) •
        (c : (Fin 1 → G) → A) (Fin.contractNth j (· * ·) ![g, h]) = 0 := by
    have h1 := congrFun (congrArg Subtype.val hc) ![g, h]
    rw [dLocallyConstant_hom_apply] at h1
    exact h1
  rw [Fin.sum_univ_two] at key
  have e1 : (fun i : Fin 1 => ![g, h] i.succ) = fun _ => h := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have e2 : Fin.contractNth (0 : Fin 2) (· * ·) ![g, h] = fun _ => g * h := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have e3 : Fin.contractNth (1 : Fin 2) (· * ·) ![g, h] = fun _ => g := funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  have p0 : (-1 : k) ^ (((0 : Fin 2) : ℕ) + 1) = -1 := by
    show (-1 : k) ^ 1 = -1
    exact pow_one _
  have p1 : (-1 : k) ^ (((1 : Fin 2) : ℕ) + 1) = 1 := by
    show (-1 : k) ^ 2 = 1
    exact neg_one_sq
  rw [e1, e2, e3, p0, p1, neg_one_smul, one_smul] at key
  show (c : (Fin 1 → G) → A) (fun _ => g * h) =
    (c : (Fin 1 → G) → A) (fun _ => g) + A.ρ g ((c : (Fin 1 → G) → A) (fun _ => h))
  rw [← sub_eq_zero, ← neg_eq_zero, ← key]
  abel
end GlobalTheory.CompanionTheory.Glob
