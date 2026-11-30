-- Prove2me | Definitions.hex_e6.hex_67.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyPBOfKeyOver
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:51.767814+00:00
-- url     : https://prove2.me/theorems/e667cc3f-a3be-429c-891b-598a19b83a93
-- title:
--   Key PBOf Key Over
-- statement:
--   Definitions and structural lemmas for Key PBOf Key Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/KeyPBOfKeyOver.lean

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_KeyBadSt
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def keyInOf {R : Type} [CommRing R] (t : SAB H (Sp R)) (th : t.PP.L.Sec) (g : ℕ) (hg : 1 ≤ g)
    (v : Fin g → (epsR R ⟶ t.G)) (hv : IsLieBasis v) (hab : IsAbelianScheme t.G)
    (hd : SmoothOfRelativeDimension g t.G.hom) (hs : Out.Sym t.G t.PP.L) (ha : Out.RelAmple t.G t.PP.L)
    (hk : Out.KTriv t.G t.PP.L) (hth : ∀ s : Sp R, ∃ x : t.G.left, t.G.hom x = s ∧ x ∈ Out.nonzeroLocus th) : KeyIn R where
  P := { A := t.G, isAb := hab, g := g, smoothDim := hd, L := t.PP.L, isLB := t.PP.isLB,
         rigid := ⟨t.PP.rig, t.PP.rigGen⟩, sym := hs, ample := ha, ktriv := hk }
  g_pos := hg
  rig := t.PP.rig
  rig_gen := t.PP.rigGen
  th := th
  th_ne := hth
  v := v
  basis := hv
end GlobalTheory.CompanionTheory.Ar.Sl.KeyBadModel


