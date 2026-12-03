-- Prove2me | Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- name    : Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:52:05.431138+00:00
-- url     : https://prove2.me/theorems/03a22d0c-551c-5342-b4d5-47b15fb7f14f
-- title:
--   Ka Tied Iff Kap Def
-- statement:
--   Definitions and structural lemmas for Ka Tied Iff Kap Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HilbertRowConditions/KaTiedIffKapDef.lean

import Definitions.hex_17.hex_45.Def_Formalism_LocalToGlobal_HilbertRowConditions_IsHilbertCF
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace Formalism.L2.Rows
open Formalism.BasicNotions Formalism.L2.Host
structure OTied (D : D7) (T : HostTied D) (C : CharFrame D) where

  pieces : KsPieces D T

  inj : Function.Injective D.what₂.OtoLL

  range : ∀ x : Qb, (∃ y : D.what₂.O, T.jLL (D.what₂.OtoLL y) = x) ↔ x ∈ OsQ (KsQ D T C pieces)
namespace OTied
variable {D : D7} {T : HostTied D} {C : CharFrame D} (X : OTied D T C)
def toQb (D : D7) (T : HostTied D) : D.what₂.O →+* Qb := T.jLL.comp D.what₂.OtoLL
theorem toQb_injective (X : OTied D T C) : Function.Injective (toQb D T) :=
  (RingHom.injective T.jLL).comp X.inj
def eO : D.what₂.O ≃+* (toQb D T).range :=
  RingEquiv.ofBijective (toQb D T).rangeRestrict ⟨fun _ _ h => X.toQb_injective (congrArg Subtype.val h),
    (toQb D T).rangeRestrict_surjective⟩
end OTied
structure KappaCompatible (D : D7) : Prop where

  big : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (τ : D.what₂.Tau) (i : Fin (D.R.sigW j).1),
    ((D.what₂.kaBig j τ i : ℤ) : ℚ) = aPlus D j τ i

  small : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ (τ : D.what₂.Tau) (c : Fin (D.R.sigW j).2),
    ((D.what₂.kaSmall j τ c : ℤ) : ℚ) = kaSmallOf D j τ c
structure GTied (D : D7) {G Pl0 T : Type} [Group G] [Fintype G] {m : ℕ}
    (A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T m) where

  eG : G ≃* G0g D.nd

  e0 : ∀ g : G, D.what₂.embLL ((Formalism.L2.DIV.idemOf A.X).coeff g) = D.ntypes.e0.coeff (eG g)
def ZetaCompatible (D : D7) : Prop :=
  ∀ (u : D.what₂.Word) (μ : D.what₂.Tup) (c : ℂ),
    (∀ (φ : D.what₂.Mu u) (F : D.what₂.Amb μ), F ∈ D.what₂.V0 μ →
      D.what₂.perCol u μ φ F = c * D.what₂.Bu u φ (D.what₂.iota μ ((D.what₂.Qsp μ).starProjection F))) →
    (∃ (φ : D.what₂.Mu u) (F : D.what₂.Amb μ), F ∈ D.what₂.V0 μ ∧ D.what₂.perCol u μ φ F ≠ 0) →
    D.what₂.zeC u μ = c
structure RowsCompatible (D : D7) (T : HostTied D) (C : CharFrame D) {nch : NChoice D} (Tp : TupTied D C nch) where

  O : OTied D T C

  ka : DV.KapDef D

  ze : ZetaCompatible D
end Formalism.L2.Rows


