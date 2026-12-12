-- Prove2me | solution 1 for SP4Compression.cellCompressible_pathConnected
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T12:14:17.488995+00:00
-- url     : https://prove2.me/submissions/0a5067a7-3ce9-40e5-ad5b-137a85ffb778

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression

set_option autoImplicit false

universe v

-- 目标 formal_statement（逐字匹配 SP4Compression.cellCompressible_pathConnected）
theorem solution (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : SP4Compression.CellCompressible Y y) : PathConnectedSpace Y := by
  have hsubpi : Subsingleton (HomotopyGroup.Pi 0 Y y) := by
    constructor
    intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro f g
    exact Quotient.sound ((hcell 0 f).some.trans (hcell 0 g).some.symm)
  haveI : Subsingleton (HomotopyGroup.Pi 0 Y y) := hsubpi
  have hsubz : Subsingleton (ZerothHomotopy Y) :=
    (HomotopyGroup.pi0EquivZerothHomotopy (X := Y) (x := y)).symm.subsingleton
  exact pathConnectedSpace_iff_zerothHomotopy.mpr ⟨⟨ZerothHomotopy.mk y⟩, hsubz⟩
