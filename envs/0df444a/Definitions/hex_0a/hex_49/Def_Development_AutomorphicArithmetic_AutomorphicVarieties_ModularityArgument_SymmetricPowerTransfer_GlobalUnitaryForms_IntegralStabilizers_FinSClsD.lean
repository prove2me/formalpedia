-- Prove2me | Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSClsD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:23:24.869673+00:00
-- url     : https://prove2.me/theorems/0a494f8c-4ffa-511c-bac1-b6ceccfd9c39
-- title:
--   Fin SCls D
-- statement:
--   Definitions and structural lemmas for Fin SCls D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinSClsD.lean

import Definitions.hex_b4.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSStab
import Definitions.hex_31.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSAbs
import Definitions.hex_c9.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSApx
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
variable {F : Type} [Field F] [NumberField F] {Δ : F}
abbrev MA (Δ : F) : Type := ∀ v : Pl F, Matrix (Fin 2) (Fin 2) (Lsq (Kv v) (cv v Δ))
def RA (Δ : F) : Subring (MA Δ) where
  carrier := {m | ∀ v, m v ∈ Dm (cv v Δ) ∧ ∀ i j, IsIntegral (Ov v) (m v i j)}
  mul_mem' {a b} ha hb v := ⟨mul_mem (ha v).1 (hb v).1, fun i j => by
    rw [Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    exact (((ha v).2 _ _).mul ((hb v).2 _ _)).add (((ha v).2 _ _).mul ((hb v).2 _ _))⟩
  one_mem' v := ⟨one_mem _, fun i j => by
    by_cases h : i = j <;> simp [Matrix.one_apply, h, isIntegral_one, isIntegral_zero]⟩
  add_mem' {a b} ha hb v := ⟨add_mem (ha v).1 (hb v).1, fun i j => ((ha v).2 i j).add ((hb v).2 i j)⟩
  zero_mem' v := ⟨zero_mem _, fun _ _ => isIntegral_zero⟩
  neg_mem' {a} ha v := ⟨neg_mem (ha v).1, fun i j => ((ha v).2 i j).neg⟩
def jA (Δ : F) : Dm Δ →+* MA Δ := RingHom.pi fun v => (lmap (cv v) Δ).mapMatrix.comp (Dm Δ).subtype
def psiA (Δ : F) : DA Δ →* (MA Δ)ˣ :=
  MonoidHom.toHomUnits (MonoidHom.pi fun v : Pl F =>
    (Units.coeHom _).comp ((DX (cv v Δ)).subtype.comp ((rpg _ fun v : Pl F => KD (cv v Δ) (Ov v)).p v)))
end UpperTheory.V.Z.Sym.Glob


