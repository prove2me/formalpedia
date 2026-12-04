-- Prove2me | Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
-- name    : Formalism_LocalToGlobal_UnitaryNorms_DatumS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:07:15.247982+00:00
-- url     : https://prove2.me/theorems/328da17b-5857-54bb-97c2-059627973cb2
-- title:
--   Datum S
-- statement:
--   Definitions and structural lemmas for Datum S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/DatumS.lean

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2
namespace Host
local instance nfOfFinHD (L : Fld) [FiniteDimensional ℚ L] : NumberField L := {}
def UnramOverE {R : Ranks} (H : Formalism.BasicNotions.Host R) (L : Fld) [hL : FiniteDimensional ℚ L] : Prop :=
  (NumberField.discr L).natAbs = (NumberField.discr H.E).natAbs ^ (Module.finrank ℚ L / Module.finrank ℚ H.E)
def IsHilbertCFE {R : Ranks} (H : Formalism.BasicNotions.Host R) (L : Fld) [hL : FiniteDimensional ℚ L] : Prop :=
  Rows.AbelOver (H.EQ) L ∧ UnramOverE H L ∧
    ∀ (L' : Fld) [FiniteDimensional ℚ L'], Rows.AbelOver (H.EQ) L' → UnramOverE H L' → L' ≤ L
end Host
section
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {K : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC}
structure HostDatumC {ex : Extra D L hT Gi Gl K Y cX} (T : LinkedFamilyData ex) where

  d3b : Host.PlacesOverCommonPrime D.host

  Tu_g : ∀ u i, (D.mem u).A.T ≠ D.host.g i

  Qw_Tu : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ∀ v ∈ ex.nch.Q w, ∀ u, ¬ Host.OverP D.host (D.mem u).A.T v

  clsK : Host.ClsRepK D.host

  clsK_Tu : ∀ c u, IsCoprime (clsK.rep c : Ideal (𝓞 D.host.K)) (Host.idK (H := D.host) (D.mem u).A.T)

  clsK_Qw : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → ∀ v ∈ ex.nch.Q w, ∀ c,
    Host.PrimeToPl (H := D.host) (clsK.rep c : Ideal (𝓞 D.host.K)) v

  LLgal : IsGalois ℚ T.host.LLQ

  HE : Fld
  HE_fd : FiniteDimensional ℚ HE
  HE_hilb : Host.IsHilbertCFE (hL := HE_fd) D.host HE

  HE_le : HE ≤ Rows.KsQ D T.host T.n.cf T.what₂.O.pieces
def HostDatumS {ex : Extra D L hT Gi Gl K Y cX} (T : LinkedFamilyData ex) : Prop := Nonempty (HostDatumC T)
end
def CMDatumFamilyClass : FamClass := fun {_} Fm =>
  LinkedFamiliesAligned Fm ∧ ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x, ∃ T : LinkedFamilyData (Fm.ex x hx i), HostDatumS T
end Formalism.L2


