-- Prove2me | Definitions.hex_85.hex_ed.Def_dusart_theta_mesh_compact_interval06
-- name    : dusart_theta_mesh_compact_interval06
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-10-17T03:00:09.489169+00:00
-- url     : https://prove2.me/theorems/85edd385-7266-4e6e-90e0-fa161e323ef5
-- title:
--   Certified theta upper interval from 8052400384 to 9663013120
-- statement:
--   Put $a=8052400384$, $b=9663013120$, $u=8052306946255057$, and $v=9662936651771238$. The Chebyshev theta function satisfies
--
--   $$10^6\theta(a)\le u\ \Longrightarrow\ \left(10^6\theta(b)\le v\quad\text{and}\quad\forall x\in[a,b),\ \theta(x)\le x+100000+x/10000\right).$$
--
--   This certifies one contiguous interval of the upper bound used in the finite fourth-power logarithmic theta estimate. The endpoint carry can be passed to the next interval.
-- source:
--   Pierre Dusart, Explicit estimates of some functions over primes, Ramanujan J.45 (2018),227-251, Theorem 4.2, pp.234-237; DOI 10.1007/s11139-016-9839-4. Complete finite interval certificate.

import Definitions.hex_e4.hex_a6.Def_dusart_theta_mesh_compact_soundness
import Theorems.hex_22.hex_0f.Thm_dusart_theta_mesh_generic_group576
import Theorems.hex_ea.hex_40.Thm_dusart_theta_mesh_generic_group577
import Theorems.hex_b4.hex_ad.Thm_dusart_theta_mesh_generic_group578
import Theorems.hex_55.hex_25.Thm_dusart_theta_mesh_generic_group579
import Theorems.hex_78.hex_1a.Thm_dusart_theta_mesh_generic_group580
import Theorems.hex_be.hex_b0.Thm_dusart_theta_mesh_generic_group581
import Theorems.hex_8d.hex_fb.Thm_dusart_theta_mesh_generic_group582
import Theorems.hex_73.hex_6f.Thm_dusart_theta_mesh_generic_group583
import Theorems.hex_e4.hex_67.Thm_dusart_theta_mesh_generic_group584
import Theorems.hex_d3.hex_5e.Thm_dusart_theta_mesh_generic_group585
import Theorems.hex_b9.hex_0a.Thm_dusart_theta_mesh_generic_group586
import Theorems.hex_ba.hex_80.Thm_dusart_theta_mesh_generic_group587
import Theorems.hex_14.hex_41.Thm_dusart_theta_mesh_generic_group588
import Theorems.hex_23.hex_cf.Thm_dusart_theta_mesh_generic_group589
import Theorems.hex_68.hex_aa.Thm_dusart_theta_mesh_generic_group590
import Theorems.hex_f7.hex_4a.Thm_dusart_theta_mesh_generic_group591
import Theorems.hex_fe.hex_a6.Thm_dusart_theta_mesh_generic_group592
import Theorems.hex_87.hex_bf.Thm_dusart_theta_mesh_generic_group593
import Theorems.hex_fa.hex_9d.Thm_dusart_theta_mesh_generic_group594
import Theorems.hex_14.hex_1f.Thm_dusart_theta_mesh_generic_group595
import Theorems.hex_ab.hex_b0.Thm_dusart_theta_mesh_generic_group596
import Theorems.hex_2b.hex_e9.Thm_dusart_theta_mesh_generic_group597
import Theorems.hex_0f.hex_ed.Thm_dusart_theta_mesh_generic_group598
import Theorems.hex_cc.hex_e5.Thm_dusart_theta_mesh_generic_group599
import Theorems.hex_77.hex_90.Thm_dusart_theta_mesh_generic_group600
import Theorems.hex_32.hex_8a.Thm_dusart_theta_mesh_generic_group601
import Theorems.hex_55.hex_83.Thm_dusart_theta_mesh_generic_group602
import Theorems.hex_fb.hex_6b.Thm_dusart_theta_mesh_generic_group603
import Theorems.hex_fb.hex_50.Thm_dusart_theta_mesh_generic_group604
import Theorems.hex_a3.hex_89.Thm_dusart_theta_mesh_generic_group605
import Theorems.hex_61.hex_f0.Thm_dusart_theta_mesh_generic_group606
import Theorems.hex_ac.hex_3b.Thm_dusart_theta_mesh_generic_group607
import Theorems.hex_86.hex_bd.Thm_dusart_theta_mesh_generic_group608
import Theorems.hex_a9.hex_7f.Thm_dusart_theta_mesh_generic_group609
import Theorems.hex_ac.hex_a6.Thm_dusart_theta_mesh_generic_group610
import Theorems.hex_a4.hex_19.Thm_dusart_theta_mesh_generic_group611
import Theorems.hex_a9.hex_b8.Thm_dusart_theta_mesh_generic_group612
import Theorems.hex_5c.hex_a3.Thm_dusart_theta_mesh_generic_group613
import Theorems.hex_d2.hex_7c.Thm_dusart_theta_mesh_generic_group614
import Theorems.hex_15.hex_b8.Thm_dusart_theta_mesh_generic_group615
import Theorems.hex_74.hex_df.Thm_dusart_theta_mesh_generic_group616
import Theorems.hex_a6.hex_36.Thm_dusart_theta_mesh_generic_group617
import Theorems.hex_4c.hex_47.Thm_dusart_theta_mesh_generic_group618
import Theorems.hex_63.hex_f5.Thm_dusart_theta_mesh_generic_group619
import Theorems.hex_de.hex_0b.Thm_dusart_theta_mesh_generic_group620
import Theorems.hex_10.hex_b9.Thm_dusart_theta_mesh_generic_group621
import Theorems.hex_a1.hex_c5.Thm_dusart_theta_mesh_generic_group622
import Theorems.hex_a0.hex_ff.Thm_dusart_theta_mesh_generic_group623
import Theorems.hex_ae.hex_26.Thm_dusart_theta_mesh_generic_group624
import Theorems.hex_8d.hex_96.Thm_dusart_theta_mesh_generic_group625
import Theorems.hex_53.hex_5f.Thm_dusart_theta_mesh_generic_group626
import Theorems.hex_ce.hex_36.Thm_dusart_theta_mesh_generic_group627
import Theorems.hex_7d.hex_15.Thm_dusart_theta_mesh_generic_group628
import Theorems.hex_35.hex_31.Thm_dusart_theta_mesh_generic_group629
import Theorems.hex_bd.hex_d6.Thm_dusart_theta_mesh_generic_group630
import Theorems.hex_c6.hex_be.Thm_dusart_theta_mesh_generic_group631
import Theorems.hex_71.hex_a1.Thm_dusart_theta_mesh_generic_group632
import Theorems.hex_20.hex_82.Thm_dusart_theta_mesh_generic_group633
import Theorems.hex_0e.hex_84.Thm_dusart_theta_mesh_generic_group634
import Theorems.hex_99.hex_e9.Thm_dusart_theta_mesh_generic_group635
import Theorems.hex_94.hex_18.Thm_dusart_theta_mesh_generic_group636
import Theorems.hex_2a.hex_c0.Thm_dusart_theta_mesh_generic_group637
import Theorems.hex_64.hex_e9.Thm_dusart_theta_mesh_generic_group638
import Theorems.hex_3d.hex_5e.Thm_dusart_theta_mesh_generic_group639
import Theorems.hex_13.hex_fd.Thm_dusart_theta_mesh_generic_group640
import Theorems.hex_b7.hex_7c.Thm_dusart_theta_mesh_generic_group641
import Theorems.hex_0e.hex_1e.Thm_dusart_theta_mesh_generic_group642
import Theorems.hex_4b.hex_5f.Thm_dusart_theta_mesh_generic_group643
import Theorems.hex_50.hex_3e.Thm_dusart_theta_mesh_generic_group644
import Theorems.hex_9a.hex_f1.Thm_dusart_theta_mesh_generic_group645
import Theorems.hex_1b.hex_52.Thm_dusart_theta_mesh_generic_group646
import Theorems.hex_2d.hex_8e.Thm_dusart_theta_mesh_generic_group647
import Theorems.hex_bb.hex_77.Thm_dusart_theta_mesh_generic_group648
import Theorems.hex_84.hex_71.Thm_dusart_theta_mesh_generic_group649
import Theorems.hex_41.hex_c1.Thm_dusart_theta_mesh_generic_group650
import Theorems.hex_ed.hex_b6.Thm_dusart_theta_mesh_generic_group651
import Theorems.hex_d7.hex_51.Thm_dusart_theta_mesh_generic_group652
import Theorems.hex_ea.hex_95.Thm_dusart_theta_mesh_generic_group653
import Theorems.hex_7f.hex_d5.Thm_dusart_theta_mesh_generic_group654
import Theorems.hex_81.hex_28.Thm_dusart_theta_mesh_generic_group655
import Theorems.hex_96.hex_48.Thm_dusart_theta_mesh_generic_group656
import Theorems.hex_b8.hex_c0.Thm_dusart_theta_mesh_generic_group657
import Theorems.hex_01.hex_75.Thm_dusart_theta_mesh_generic_group658
import Theorems.hex_43.hex_21.Thm_dusart_theta_mesh_generic_group659
import Theorems.hex_e3.hex_43.Thm_dusart_theta_mesh_generic_group660
import Theorems.hex_d0.hex_ec.Thm_dusart_theta_mesh_generic_group661
import Theorems.hex_7b.hex_c6.Thm_dusart_theta_mesh_generic_group662
import Theorems.hex_6b.hex_e9.Thm_dusart_theta_mesh_generic_group663
import Theorems.hex_4e.hex_6f.Thm_dusart_theta_mesh_generic_group664
import Theorems.hex_92.hex_15.Thm_dusart_theta_mesh_generic_group665
import Theorems.hex_5d.hex_86.Thm_dusart_theta_mesh_generic_group666
import Theorems.hex_d3.hex_0b.Thm_dusart_theta_mesh_generic_group667
import Theorems.hex_7d.hex_37.Thm_dusart_theta_mesh_generic_group668
import Theorems.hex_00.hex_b7.Thm_dusart_theta_mesh_generic_group669
import Theorems.hex_3d.hex_c6.Thm_dusart_theta_mesh_generic_group670
import Theorems.hex_17.hex_6f.Thm_dusart_theta_mesh_generic_group671
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace DusartCompactIntervals
theorem interval6_generic : DusartNumeric.GenericSpec 8052400384 9663013120 8052306946255057 9662936651771238 := by
 intro S step compose
 exact (compose (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group576 S step @compose) (compose (dusart_theta_mesh_generic_group577 S step @compose) (dusart_theta_mesh_generic_group578 S step @compose))) (compose (dusart_theta_mesh_generic_group579 S step @compose) (compose (dusart_theta_mesh_generic_group580 S step @compose) (dusart_theta_mesh_generic_group581 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group582 S step @compose) (compose (dusart_theta_mesh_generic_group583 S step @compose) (dusart_theta_mesh_generic_group584 S step @compose))) (compose (dusart_theta_mesh_generic_group585 S step @compose) (compose (dusart_theta_mesh_generic_group586 S step @compose) (dusart_theta_mesh_generic_group587 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group588 S step @compose) (compose (dusart_theta_mesh_generic_group589 S step @compose) (dusart_theta_mesh_generic_group590 S step @compose))) (compose (dusart_theta_mesh_generic_group591 S step @compose) (compose (dusart_theta_mesh_generic_group592 S step @compose) (dusart_theta_mesh_generic_group593 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group594 S step @compose) (compose (dusart_theta_mesh_generic_group595 S step @compose) (dusart_theta_mesh_generic_group596 S step @compose))) (compose (dusart_theta_mesh_generic_group597 S step @compose) (compose (dusart_theta_mesh_generic_group598 S step @compose) (dusart_theta_mesh_generic_group599 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group600 S step @compose) (compose (dusart_theta_mesh_generic_group601 S step @compose) (dusart_theta_mesh_generic_group602 S step @compose))) (compose (dusart_theta_mesh_generic_group603 S step @compose) (compose (dusart_theta_mesh_generic_group604 S step @compose) (dusart_theta_mesh_generic_group605 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group606 S step @compose) (compose (dusart_theta_mesh_generic_group607 S step @compose) (dusart_theta_mesh_generic_group608 S step @compose))) (compose (dusart_theta_mesh_generic_group609 S step @compose) (compose (dusart_theta_mesh_generic_group610 S step @compose) (dusart_theta_mesh_generic_group611 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group612 S step @compose) (compose (dusart_theta_mesh_generic_group613 S step @compose) (dusart_theta_mesh_generic_group614 S step @compose))) (compose (dusart_theta_mesh_generic_group615 S step @compose) (compose (dusart_theta_mesh_generic_group616 S step @compose) (dusart_theta_mesh_generic_group617 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group618 S step @compose) (compose (dusart_theta_mesh_generic_group619 S step @compose) (dusart_theta_mesh_generic_group620 S step @compose))) (compose (dusart_theta_mesh_generic_group621 S step @compose) (compose (dusart_theta_mesh_generic_group622 S step @compose) (dusart_theta_mesh_generic_group623 S step @compose))))))) (compose (compose (compose (compose (compose (dusart_theta_mesh_generic_group624 S step @compose) (compose (dusart_theta_mesh_generic_group625 S step @compose) (dusart_theta_mesh_generic_group626 S step @compose))) (compose (dusart_theta_mesh_generic_group627 S step @compose) (compose (dusart_theta_mesh_generic_group628 S step @compose) (dusart_theta_mesh_generic_group629 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group630 S step @compose) (compose (dusart_theta_mesh_generic_group631 S step @compose) (dusart_theta_mesh_generic_group632 S step @compose))) (compose (dusart_theta_mesh_generic_group633 S step @compose) (compose (dusart_theta_mesh_generic_group634 S step @compose) (dusart_theta_mesh_generic_group635 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group636 S step @compose) (compose (dusart_theta_mesh_generic_group637 S step @compose) (dusart_theta_mesh_generic_group638 S step @compose))) (compose (dusart_theta_mesh_generic_group639 S step @compose) (compose (dusart_theta_mesh_generic_group640 S step @compose) (dusart_theta_mesh_generic_group641 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group642 S step @compose) (compose (dusart_theta_mesh_generic_group643 S step @compose) (dusart_theta_mesh_generic_group644 S step @compose))) (compose (dusart_theta_mesh_generic_group645 S step @compose) (compose (dusart_theta_mesh_generic_group646 S step @compose) (dusart_theta_mesh_generic_group647 S step @compose)))))) (compose (compose (compose (compose (dusart_theta_mesh_generic_group648 S step @compose) (compose (dusart_theta_mesh_generic_group649 S step @compose) (dusart_theta_mesh_generic_group650 S step @compose))) (compose (dusart_theta_mesh_generic_group651 S step @compose) (compose (dusart_theta_mesh_generic_group652 S step @compose) (dusart_theta_mesh_generic_group653 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group654 S step @compose) (compose (dusart_theta_mesh_generic_group655 S step @compose) (dusart_theta_mesh_generic_group656 S step @compose))) (compose (dusart_theta_mesh_generic_group657 S step @compose) (compose (dusart_theta_mesh_generic_group658 S step @compose) (dusart_theta_mesh_generic_group659 S step @compose))))) (compose (compose (compose (dusart_theta_mesh_generic_group660 S step @compose) (compose (dusart_theta_mesh_generic_group661 S step @compose) (dusart_theta_mesh_generic_group662 S step @compose))) (compose (dusart_theta_mesh_generic_group663 S step @compose) (compose (dusart_theta_mesh_generic_group664 S step @compose) (dusart_theta_mesh_generic_group665 S step @compose)))) (compose (compose (dusart_theta_mesh_generic_group666 S step @compose) (compose (dusart_theta_mesh_generic_group667 S step @compose) (dusart_theta_mesh_generic_group668 S step @compose))) (compose (dusart_theta_mesh_generic_group669 S step @compose) (compose (dusart_theta_mesh_generic_group670 S step @compose) (dusart_theta_mesh_generic_group671 S step @compose))))))))
theorem interval6 : DusartMeshUpper.Literal.Spec 8052400384 9663013120 8052306946255057 9662936651771238 :=
 DusartProvedBridge.interpret interval6_generic
end DusartCompactIntervals


