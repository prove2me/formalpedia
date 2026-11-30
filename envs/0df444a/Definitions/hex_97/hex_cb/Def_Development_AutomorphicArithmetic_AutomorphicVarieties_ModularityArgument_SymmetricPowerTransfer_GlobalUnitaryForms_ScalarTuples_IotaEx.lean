-- Prove2me | Definitions.hex_97.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IotaEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IotaEx
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:20:50.766249+00:00
-- url     : https://prove2.me/theorems/97cb5fb4-dd98-5593-8207-cd1fcacfcb2d
-- title:
--   Iota Ex
-- statement:
--   Definitions and structural lemmas for Iota Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/IotaEx.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
section Int
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
end Int
section Closure
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
end Closure
section Maps
variable {K K' : Type} [Field K] [Field K'] (f : K →+* K') (Δ : K)
theorem lmap_star (x : Lsq K Δ) : lmap f Δ (star x) = star (lmap f Δ x) := by
  ext <;> simp [lmap]
def mapU : U3 Δ →* U3 (f Δ) where
  toFun g := ⟨(lmap f Δ).mapMatrix (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ)), by
    have e : star ((lmap f Δ).mapMatrix (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ))) =
        (lmap f Δ).mapMatrix (star (g : Matrix (Fin 3) (Fin 3) (Lsq K Δ))) := by
      ext i j : 1
      simp [Matrix.star_apply, lmap_star]
    constructor
    · rw [e, ← map_mul, g.2.1, map_one]
    · rw [e, ← map_mul, g.2.2, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
theorem map_wJ : GeneralLinearGroup.map (lmap f Δ) (wJ Δ) = wJ (f Δ) := by
  apply Units.ext
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [wJ]
def mapD : DX Δ →* DX (f Δ) :=
  ((GeneralLinearGroup.map (lmap f Δ)).comp (DX Δ).subtype).codRestrict (DX (f Δ)) fun g => by
    have h : GeneralLinearGroup.map (starRingEnd (Lsq K Δ)) g.1 = (MulAut.conj (wJ Δ)⁻¹).toMonoidHom g.1 := g.2
    have c : GeneralLinearGroup.map (starRingEnd (Lsq K' (f Δ))) (GeneralLinearGroup.map (lmap f Δ) g.1) =
        GeneralLinearGroup.map (lmap f Δ) (GeneralLinearGroup.map (starRingEnd (Lsq K Δ)) g.1) := by
      apply Units.ext
      ext i j : 1
      simp [starRingEnd_apply, lmap_star]
    change GeneralLinearGroup.map (starRingEnd (Lsq K' (f Δ))) (GeneralLinearGroup.map (lmap f Δ) g.1) =
      (MulAut.conj (wJ (f Δ))⁻¹).toMonoidHom (GeneralLinearGroup.map (lmap f Δ) g.1)
    rw [c, h]
    simp [MulAut.conj_apply, map_wJ]
end Maps
section Places
variable {F : Type} [Field F] [NumberField F]
end Places
def toRP {I H : Type} [Group H] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)} (p : ∀ v, H →* Gv v)
    (h : ∀ g, ∀ᶠ v in Filter.cofinite, p v g ∈ K v) : H →* RP Gv K :=
  (Pi.monoidHom p).codRestrict (RP Gv K) h
end UpperTheory.V.Z.Sym.Glob


