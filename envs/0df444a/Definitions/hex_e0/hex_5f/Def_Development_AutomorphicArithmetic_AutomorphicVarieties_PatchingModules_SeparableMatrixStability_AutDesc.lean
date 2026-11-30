-- Prove2me | Definitions.hex_e0.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AutDesc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_AutDesc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:15:12.299136+00:00
-- url     : https://prove2.me/theorems/e05fd81d-2fb7-5390-b695-bb3ad08efd0c
-- title:
--   Aut Desc
-- statement:
--   Definitions and structural lemmas for Aut Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/AutDesc.lean

import Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
import Definitions.hex_16.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_ResidDesc
import Definitions.hex_b1.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PairDesc
import Definitions.hex_ea.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_ComapLam
import Definitions.hex_d8.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
open scoped TensorProduct
noncomputable section
section
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G0 G0' G G' : Glob l L} {n : ℕ} {O : Type} [CommRing O] [IsLocalRing O]
  [Algebra ℤ_[l] O] {r : Resid G0.frame O n} {r' : Resid G0'.frame O n} {B : Type} [CommRing B] [Algebra O B] [IsCO O B]
  {u : Pair r B} {u' : Pair r' B} {J : Ideal B} {σ : Type} {D : ℕ}
@[reducible] def baseDesc (b : TWBase u J σ D) (hr : r.psib = r'.psib) (hψ : u'.ψ = u.ψ) : TWBase u' J σ D where
  wt := b.wt
  wt_res k := by rw [← hr]; exact b.wt_res k
  lam := b.lam
  segmentWeightExponent k := by rw [hψ]; exact b.segmentWeightExponent k
  M := b.M
  smul_lam := b.smul_lam
  free := b.free
  fin := b.fin
  supp := b.supp
variable {b : TWBase u J σ D} {h : G.Hom G0} {h' : G'.Hom G0'} {q : ℕ} {ut : Fin q → Fin n → O} {N : ℕ}
@[reducible] def ringDesc (A : TWRing b h ut N) (hr : r.psib = r'.psib) (hψ : u'.ψ = u.ψ)
    (rN' : Resid G'.frame O n) (hc : Glob.Compat h' rN' r') (p' : Pair rN' A.R) (hp : p'.ψ = A.p.ψ) :
    TWRing (baseDesc b hr hψ) h' ut N where
  rN := rN'
  compat := hc
  R := A.R
  p := p'
  s := A.s
  s_w k := by rw [hp]; exact A.s_w k
  U := A.U
  U_res := A.U_res
  M := A.M
  a := A.a
  le_a := A.le_a
  rk := A.rk
  e := A.e
  e_smul := A.e_smul
def MapsP (A : TWRing b h ut N) (Nq : Fin q → ℕ) (P : Fin q → Polynomial B) : Prop :=
  ∃ (θ : A.R →ₐ[O] Sp P fun j i => algebraMap O B (ut j i))
    (φ : (Sp P fun j i => algebraMap O B (ut j i)) ⊗[B] b.M →+ A.X)
    (ψ : A.X →+ (Sp P fun j i => algebraMap O B (ut j i)) ⊗[B] b.M),
    (A.p.Maps θ.toRingHom ((u.D.comap h.p₀).map (algebraMap B _)) fun v i => pushCh (algebraMap B _) (u.ψ v i)) ∧
    (∀ z, θ (A.s z) = algebraMap B _ (b.lam (MvPowerSeries.constantCoeff z))) ∧
    (∀ j i, θ (A.U j i) = Sp.u _ _ j i) ∧
    (∀ (t : A.R) z, φ (θ t • z) = t • φ z) ∧ (∀ (t : A.R) z, ψ (t • z) = θ t • ψ z) ∧
    (∀ z, φ (ψ z) = fEl Nq A.U • z) ∧ ∀ z, ψ (φ z) = θ (fEl Nq A.U) • z
end


