-- Prove2me | Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
-- name    : Formalism_LocalToGlobal_InertKernelTheory_StatementIota
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:44:19.291909+00:00
-- url     : https://prove2.me/theorems/85cc70d3-e78d-402f-8cb1-2609e5af1e4d
-- title:
--   Statement Iota
-- statement:
--   Definitions and structural lemmas for Statement Iota, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/StatementIota.lean

import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions
def IotaExt {p : ℕ} [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : ℂ ≃+* ℂ_[p]) : Prop :=
  ∀ x : Formalism.MainNotions.TaylorLogMetric.Qbar, ι (x : ℂ) = lam x
def taylorSer (D : D7) {N N' : ℕ} (G : Formalism.MainNotions.TaylorLogMetric.VC D N N' → ℂ) :
    MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ :=
  fun α => Formalism.MainNotions.TaylorLogMetric.taylor D G α
def AlgCoef (D : D7) {N N' : ℕ} (G : Formalism.MainNotions.TaylorLogMetric.VC D N N' → ℂ) : Prop :=
  ∀ α : Formalism.MainNotions.TaylorLogMetric.Mono D N N', Formalism.MainNotions.TaylorLogMetric.taylor D G α ∈ Formalism.MainNotions.TaylorLogMetric.Qbar
def LamExt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]), ∃ ι : ℂ ≃+* ℂ_[p], IotaExt lam ι
def LamCIota : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : ℂ ≃+* ℂ_[p]), IotaExt lam ι →
    (∀ x : ℂ, x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar → Formalism.MainNotions.TaylorLogMetric.lamC lam x = ι x) ∧
    (∀ x : ℂ, x ∉ Formalism.MainNotions.TaylorLogMetric.Qbar → Formalism.MainNotions.TaylorLogMetric.lamC lam x = 0)
def PSerIota : Prop :=
  ∀ (D : D7) (N N' p : ℕ) [Fact p.Prime] (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : ℂ ≃+* ℂ_[p]), IotaExt lam ι →
    ∀ G : Formalism.MainNotions.TaylorLogMetric.VC D N N' → ℂ, AlgCoef D G →
      Formalism.MainNotions.TaylorLogMetric.pSer D lam G = MvPowerSeries.map ι.toRingHom (taylorSer D G)
def CombIota : Prop :=
  ∀ (D : D7) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D) (N N' p : ℕ) [Fact p.Prime]
    (lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p]) (ι : ℂ ≃+* ℂ_[p]), IotaExt lam ι →
    ∀ (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
      (F : MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]),
      (∀ (x : Formalism.MainNotions.TaylorLogMetric.VC D N N') (L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
          (L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
          Formalism.MainNotions.TaylorLogMetric.TorsPrime D p (Formalism.MainNotions.TaylorLogMetric.La D T L L') x →
          Formalism.MainNotions.TaylorLogMetric.admitted D N N' L₁ L₁' ∧ Formalism.MainNotions.TaylorLogMetric.EqAt D p L L₁ ∧ Formalism.MainNotions.TaylorLogMetric.EqAt D p L' L₁' →
          AlgCoef D (Formalism.MainNotions.TaylorLogMetric.U D T x (e N N' L₁ L₁'))) →
      Formalism.MainNotions.TaylorLogMetric.IsComb D T e lam L L' F →
      ∃ (m : ℕ) (r : Fin m → ℂ_[p]) (t : Fin m → Formalism.MainNotions.TaylorLogMetric.VC D N N')
        (L₁ : Fin m → Submodule (𝓞 D.host.E) (Fin N → D.host.E))
        (L₁' : Fin m → Submodule (𝓞 D.host.E) (Fin N' → D.host.E)),
        (∀ k, Formalism.MainNotions.TaylorLogMetric.IsIntP (r k)) ∧ (∀ k, Formalism.MainNotions.TaylorLogMetric.TorsPrime D p (Formalism.MainNotions.TaylorLogMetric.La D T L L') (t k)) ∧
        (∀ k, Formalism.MainNotions.TaylorLogMetric.admitted D N N' (L₁ k) (L₁' k) ∧ Formalism.MainNotions.TaylorLogMetric.EqAt D p L (L₁ k) ∧
          Formalism.MainNotions.TaylorLogMetric.EqAt D p L' (L₁' k)) ∧
        F = ∑ k, algebraMap ℂ_[p] (MvPowerSeries (D.what₂.Tau × Fin N' × Fin N) ℂ_[p]) (r k) *
          MvPowerSeries.map ι.toRingHom (taylorSer D (Formalism.MainNotions.TaylorLogMetric.U D T (t k) (e N N' (L₁ k) (L₁' k))))
end Formalism.L2.KerInert


