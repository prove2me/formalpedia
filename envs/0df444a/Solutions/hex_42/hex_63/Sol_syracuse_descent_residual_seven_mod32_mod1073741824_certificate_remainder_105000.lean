-- Prove2me | solution 1 for syracuse_descent_residual_seven_mod32_mod1073741824_certificate_remainder_105000
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T01:26:06.387145+00:00
-- url     : https://prove2.me/submissions/f83b0994-2db2-4ff8-84fe-0bb1cb9f3006
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_df.hex_ed.Def_syracuseSevenMod32New21Step11Classes
import Definitions.hex_38.hex_a1.Def_syracuseSevenMod32New21Step12Classes
import Definitions.hex_6a.hex_c9.Def_syracuseSevenMod32New22Step11Classes
import Definitions.hex_e3.hex_f5.Def_syracuseSevenMod32New22Step12Classes
import Definitions.hex_d3.hex_04.Def_syracuseSevenMod32New22Step13Classes
import Definitions.hex_01.hex_bd.Def_syracuseSevenMod32New23Step11Chunk01Classes
import Definitions.hex_bb.hex_96.Def_syracuseSevenMod32New23Step12Chunk01Classes
import Definitions.hex_9c.hex_70.Def_syracuseSevenMod32New23Step13Chunk01Classes
import Definitions.hex_39.hex_85.Def_syracuseSevenMod32New23Step13Chunk02Classes
import Definitions.hex_83.hex_bf.Def_syracuseSevenMod32New24Step11Chunk01Classes
import Definitions.hex_17.hex_c0.Def_syracuseSevenMod32New24Step12Chunk01Classes
import Definitions.hex_30.hex_ad.Def_syracuseSevenMod32New24Step13Chunk01Classes
import Definitions.hex_70.hex_55.Def_syracuseSevenMod32New24Step13Chunk02Classes
import Definitions.hex_b1.hex_e9.Def_syracuseSevenMod32New24Step14Chunk01Classes
import Definitions.hex_50.hex_cd.Def_syracuseSevenMod32New24Step14Chunk02Classes
import Definitions.hex_83.hex_7c.Def_syracuseSevenMod32New24Step14Chunk03Classes
import Definitions.hex_e0.hex_60.Def_syracuseSevenMod32New24Step14Chunk04Classes
import Definitions.hex_85.hex_40.Def_syracuseSevenMod32New24Step14Chunk05Classes
import Definitions.hex_63.hex_c6.Def_syracuseSevenMod32New25Step11Chunk01Classes
import Definitions.hex_e6.hex_bb.Def_syracuseSevenMod32New25Step12Chunk01Classes
import Definitions.hex_48.hex_05.Def_syracuseSevenMod32New25Step13Chunk01Classes
import Definitions.hex_d1.hex_fd.Def_syracuseSevenMod32New25Step13Chunk02Classes
import Definitions.hex_7a.hex_fd.Def_syracuseSevenMod32New25Step14Chunk01Classes
import Definitions.hex_9e.hex_be.Def_syracuseSevenMod32New25Step14Chunk02Classes
import Definitions.hex_98.hex_95.Def_syracuseSevenMod32New25Step14Chunk03Classes
import Definitions.hex_19.hex_51.Def_syracuseSevenMod32New25Step14Chunk04Classes
import Definitions.hex_2e.hex_eb.Def_syracuseSevenMod32New25Step14Chunk05Classes
import Definitions.hex_18.hex_16.Def_syracuseSevenMod32New25Step15Chunk01Classes
import Definitions.hex_66.hex_6e.Def_syracuseSevenMod32New25Step15Chunk02Classes
import Definitions.hex_32.hex_a6.Def_syracuseSevenMod32New25Step15Chunk03Classes
import Definitions.hex_48.hex_f4.Def_syracuseSevenMod32New25Step15Chunk04Classes
import Definitions.hex_05.hex_65.Def_syracuseSevenMod32New25Step15Chunk05Classes
import Definitions.hex_a3.hex_8e.Def_syracuseSevenMod32New25Step15Chunk06Classes
import Definitions.hex_4e.hex_9a.Def_syracuseSevenMod32New25Step15Chunk07Classes
import Definitions.hex_cb.hex_26.Def_syracuseSevenMod32New25Step15Chunk08Classes
import Definitions.hex_ea.hex_34.Def_syracuseSevenMod32New25Step15Chunk09Classes
import Definitions.hex_09.hex_2a.Def_syracuseSevenMod32New25Step15Chunk10Classes
import Definitions.hex_e9.hex_89.Def_syracuseSevenMod32New25Step15Chunk11Classes
import Definitions.hex_70.hex_11.Def_syracuseSevenMod32New25Step15Chunk12Classes
import Definitions.hex_2b.hex_00.Def_syracuseSevenMod32New25Step15Chunk13Classes
import Definitions.hex_4d.hex_74.Def_syracuseSevenMod32New30Step14Wave20Chunk01Classes
import Definitions.hex_c4.hex_07.Def_syracuseSevenMod32New30Step14Wave20Chunk02Classes
import Definitions.hex_48.hex_de.Def_syracuseSevenMod32New30Step14Wave20Chunk03Classes
import Definitions.hex_29.hex_c5.Def_syracuseSevenMod32New30Step14Wave20Chunk04Classes
import Definitions.hex_33.hex_41.Def_syracuseSevenMod32New30Step14Wave20Chunk05Classes
import Definitions.hex_b6.hex_dc.Def_syracuseSevenMod32New30Step14Wave20Chunk06Classes
import Definitions.hex_df.hex_8c.Def_syracuseSevenMod32New30Step14Wave20Chunk07Classes
import Definitions.hex_8d.hex_9e.Def_syracuseSevenMod32New30Step14Wave20Chunk08Classes
import Definitions.hex_e7.hex_c8.Def_syracuseSevenMod32New30Step14Wave20Chunk09Classes
import Definitions.hex_0f.hex_21.Def_syracuseSevenMod32New30Step14Wave20Chunk10Classes
import Definitions.hex_8c.hex_0f.Def_syracuseSevenMod32New30Step14Wave20Chunk11Classes
import Definitions.hex_da.hex_e2.Def_syracuseSevenMod32New30Step14Wave20Chunk12Classes
import Definitions.hex_2e.hex_89.Def_syracuseSevenMod32New30Step14Wave20Chunk13Classes
import Definitions.hex_7c.hex_fd.Def_syracuseSevenMod32New30Step14Wave20Chunk14Classes
import Definitions.hex_0d.hex_8c.Def_syracuseSevenMod32New30Step14Wave20Chunk15Classes
import Definitions.hex_03.hex_68.Def_syracuseSevenMod32New30Step14Wave20Chunk16Classes
import Definitions.hex_ae.hex_c3.Def_syracuseSevenMod32New30Step14Wave20Chunk17Classes
import Definitions.hex_3b.hex_bc.Def_syracuseSevenMod32New30Step14Wave20Chunk18Classes
import Definitions.hex_39.hex_15.Def_syracuseSevenMod32New30Step14Wave20Chunk19Classes
import Definitions.hex_66.hex_94.Def_syracuseSevenMod32New30Step14Wave20Chunk20Classes
import Definitions.hex_e3.hex_69.Def_syracuseSevenMod32New30Step14Wave21Chunk21Classes
import Definitions.hex_a5.hex_1e.Def_syracuseSevenMod32New30Step14Wave21Chunk22Classes
import Definitions.hex_16.hex_93.Def_syracuseSevenMod32New30Step14Wave21Chunk23Classes
import Definitions.hex_15.hex_c7.Def_syracuseSevenMod32New30Step14Wave21Chunk24Classes
import Definitions.hex_6c.hex_a4.Def_syracuseSevenMod32New30Step14Wave21Chunk25Classes
import Definitions.hex_dc.hex_a7.Def_syracuseSevenMod32New30Step14Wave21Chunk26Classes
import Definitions.hex_0d.hex_35.Def_syracuseSevenMod32New30Step14Wave21Chunk27Classes
import Definitions.hex_01.hex_ed.Def_syracuseSevenMod32New30Step14Wave21Chunk28Classes
import Definitions.hex_4b.hex_f2.Def_syracuseSevenMod32New30Step14Wave21Chunk29Classes
import Definitions.hex_e4.hex_16.Def_syracuseSevenMod32New30Step14Wave21Chunk30Classes
import Definitions.hex_af.hex_54.Def_syracuseSevenMod32New30Step14Wave21Chunk31Classes
import Definitions.hex_76.hex_64.Def_syracuseSevenMod32New30Step14Wave21Chunk32Classes
import Definitions.hex_79.hex_53.Def_syracuseSevenMod32New30Step14Wave21Chunk33Classes
import Definitions.hex_91.hex_9d.Def_syracuseSevenMod32New30Step14Wave21Chunk34Classes
import Definitions.hex_c0.hex_54.Def_syracuseSevenMod32New30Step14Wave21Chunk35Classes
import Definitions.hex_0e.hex_1d.Def_syracuseSevenMod32New30Step14Wave21Chunk36Classes
import Definitions.hex_6e.hex_83.Def_syracuseSevenMod32New30Step14Wave21Chunk37Classes
import Definitions.hex_d9.hex_b0.Def_syracuseSevenMod32New30Step14Wave21Chunk38Classes
import Definitions.hex_87.hex_51.Def_syracuseSevenMod32New30Step14Wave21Chunk39Classes
import Definitions.hex_8e.hex_69.Def_syracuseSevenMod32New30Step14Wave21Chunk40Classes
import Definitions.hex_50.hex_46.Def_syracuseSevenMod32New30Step14Wave22Chunk41Classes
import Definitions.hex_4c.hex_55.Def_syracuseSevenMod32New30Step14Wave22Chunk42Classes
import Definitions.hex_bb.hex_0c.Def_syracuseSevenMod32New30Step14Wave22Chunk43Classes
import Definitions.hex_fb.hex_6e.Def_syracuseSevenMod32New30Step14Wave22Chunk44Classes
import Definitions.hex_55.hex_36.Def_syracuseSevenMod32New30Step14Wave22Chunk45Classes
import Definitions.hex_c1.hex_99.Def_syracuseSevenMod32New30Step14Wave22Chunk46Classes
import Definitions.hex_71.hex_ed.Def_syracuseSevenMod32New30Step14Wave22Chunk47Classes
import Definitions.hex_9f.hex_07.Def_syracuseSevenMod32New30Step14Wave22Chunk48Classes
import Definitions.hex_12.hex_42.Def_syracuseSevenMod32New30Step14Wave22Chunk49Classes
import Definitions.hex_f2.hex_ef.Def_syracuseSevenMod32New30Step14Wave22Chunk50Classes
import Definitions.hex_ee.hex_2b.Def_syracuseSevenMod32New30Step14Wave22Chunk51Classes
import Definitions.hex_60.hex_29.Def_syracuseSevenMod32New30Step14Wave22Chunk52Classes
import Definitions.hex_a1.hex_c0.Def_syracuseSevenMod32New30Step14Wave22Chunk53Classes
import Definitions.hex_28.hex_51.Def_syracuseSevenMod32New30Step14Wave22Chunk54Classes
import Definitions.hex_db.hex_97.Def_syracuseSevenMod32New30Step14Wave22Chunk55Classes
import Definitions.hex_8d.hex_17.Def_syracuseSevenMod32New30Step14Wave22Chunk56Classes
import Definitions.hex_c3.hex_d9.Def_syracuseSevenMod32New30Step14Wave22Chunk57Classes
import Definitions.hex_f4.hex_a7.Def_syracuseSevenMod32New30Step14Wave22Chunk58Classes
import Definitions.hex_f3.hex_65.Def_syracuseSevenMod32New30Step14Wave22Chunk59Classes
import Definitions.hex_45.hex_c3.Def_syracuseSevenMod32New30Step14Wave22Chunk60Classes
import Definitions.hex_01.hex_81.Def_syracuseSevenMod32New30Step14Wave23Chunk61Classes
import Definitions.hex_36.hex_96.Def_syracuseSevenMod32New30Step14Wave23Chunk62Classes
import Definitions.hex_82.hex_2c.Def_syracuseSevenMod32New30Step14Wave23Chunk63Classes
import Definitions.hex_fe.hex_82.Def_syracuseSevenMod32New30Step14Wave23Chunk64Classes
import Definitions.hex_e9.hex_51.Def_syracuseSevenMod32New30Step14Wave23Chunk65Classes
import Definitions.hex_83.hex_6b.Def_syracuseSevenMod32New30Step14Wave23Chunk66Classes
import Definitions.hex_f5.hex_e3.Def_syracuseSevenMod32New30Step14Wave23Chunk67Classes
import Definitions.hex_65.hex_f4.Def_syracuseSevenMod32New30Step14Wave23Chunk68Classes
import Definitions.hex_52.hex_ac.Def_syracuseSevenMod32New30Step14Wave23Chunk69Classes
import Definitions.hex_d6.hex_b3.Def_syracuseSevenMod32New30Step14Wave23Chunk70Classes
import Definitions.hex_19.hex_dc.Def_syracuseSevenMod32New30Step14Wave23Chunk71Classes
import Definitions.hex_d7.hex_36.Def_syracuseSevenMod32New30Step14Wave23Chunk72Classes
import Definitions.hex_04.hex_7d.Def_syracuseSevenMod32New30Step14Wave23Chunk73Classes
import Definitions.hex_08.hex_03.Def_syracuseSevenMod32New30Step14Wave23Chunk74Classes
import Definitions.hex_f7.hex_77.Def_syracuseSevenMod32New30Step14Wave23Chunk75Classes
import Definitions.hex_a3.hex_29.Def_syracuseSevenMod32New30Step14Wave23Chunk76Classes
import Definitions.hex_c3.hex_ae.Def_syracuseSevenMod32New30Step14Wave23Chunk77Classes
import Definitions.hex_25.hex_69.Def_syracuseSevenMod32New30Step14Wave23Chunk78Classes
import Definitions.hex_d5.hex_50.Def_syracuseSevenMod32New30Step14Wave23Chunk79Classes
import Definitions.hex_e8.hex_32.Def_syracuseSevenMod32New30Step14Wave23Chunk80Classes
import Definitions.hex_f1.hex_1e.Def_syracuseSevenMod32New30Step14Wave24Chunk81Classes
import Definitions.hex_3a.hex_75.Def_syracuseSevenMod32New30Step14Wave24Chunk82Classes
import Definitions.hex_db.hex_08.Def_syracuseSevenMod32New30Step14Wave24Chunk83Classes
import Definitions.hex_85.hex_a9.Def_syracuseSevenMod32New30Step14Wave24Chunk84Classes
import Definitions.hex_a5.hex_76.Def_syracuseSevenMod32New30Step14Wave24Chunk85Classes
import Definitions.hex_e4.hex_f4.Def_syracuseSevenMod32New30Step14Wave24Chunk86Classes
import Definitions.hex_b2.hex_40.Def_syracuseSevenMod32New30Step14Wave24Chunk87Classes
import Definitions.hex_57.hex_24.Def_syracuseSevenMod32New30Step14Wave24Chunk88Classes
import Definitions.hex_a9.hex_bf.Def_syracuseSevenMod32New30Step14Wave24Chunk89Classes
import Definitions.hex_b8.hex_49.Def_syracuseSevenMod32New30Step14Wave24Chunk90Classes
import Definitions.hex_8b.hex_8e.Def_syracuseSevenMod32New30Step14Wave24Chunk91Classes
import Definitions.hex_42.hex_f4.Def_syracuseSevenMod32New30Step14Wave24Chunk92Classes
import Definitions.hex_f8.hex_36.Def_syracuseSevenMod32New30Step14Wave24Chunk93Classes
import Definitions.hex_f5.hex_57.Def_syracuseSevenMod32New30Step14Wave24Chunk94Classes
import Definitions.hex_1c.hex_db.Def_syracuseSevenMod32New30Step14Wave24Chunk95Classes
import Definitions.hex_53.hex_75.Def_syracuseSevenMod32New30Step14Wave24Chunk96Classes
import Definitions.hex_21.hex_1b.Def_syracuseSevenMod32New30Step14Wave24Chunk97Classes
import Definitions.hex_72.hex_cc.Def_syracuseSevenMod32New30Step14Wave24Chunk98Classes
import Definitions.hex_1b.hex_68.Def_syracuseSevenMod32New30Step14Wave24Chunk99Classes
import Definitions.hex_e1.hex_d3.Def_syracuseSevenMod32New30Step14Wave24Chunk100Classes
import Definitions.hex_6b.hex_cd.Def_syracuseSevenMod32New30Step14Wave25Chunk101Classes
import Definitions.hex_95.hex_3a.Def_syracuseSevenMod32New30Step14Wave25Chunk102Classes
import Definitions.hex_d1.hex_5d.Def_syracuseSevenMod32New30Step14Wave25Chunk103Classes
import Definitions.hex_90.hex_c6.Def_syracuseSevenMod32New30Step14Wave25Chunk104Classes
import Definitions.hex_d3.hex_fb.Def_syracuseSevenMod32New30Step14Wave25Chunk105Classes
import Definitions.hex_38.hex_2c.Def_syracuseSevenMod32New30Step14Wave25Chunk106Classes
import Definitions.hex_24.hex_1e.Def_syracuseSevenMod32New30Step14Wave25Chunk107Classes
import Definitions.hex_9d.hex_90.Def_syracuseSevenMod32New30Step14Wave25Chunk108Classes
import Definitions.hex_fb.hex_04.Def_syracuseSevenMod32New30Step14Wave25Chunk109Classes
import Definitions.hex_79.hex_60.Def_syracuseSevenMod32New30Step14Wave25Chunk110Classes
import Definitions.hex_86.hex_f4.Def_syracuseSevenMod32New30Step14Wave25Chunk111Classes
import Definitions.hex_71.hex_bb.Def_syracuseSevenMod32New30Step14Wave25Chunk112Classes
import Definitions.hex_1e.hex_0d.Def_syracuseSevenMod32New30Step14Wave25Chunk113Classes
import Definitions.hex_a1.hex_7d.Def_syracuseSevenMod32New30Step14Wave25Chunk114Classes
import Definitions.hex_bf.hex_0e.Def_syracuseSevenMod32New30Step14Wave25Chunk115Classes
import Definitions.hex_d5.hex_a1.Def_syracuseSevenMod32New30Step14Wave25Chunk116Classes
import Definitions.hex_65.hex_fe.Def_syracuseSevenMod32New30Step14Wave25Chunk117Classes
import Definitions.hex_93.hex_b3.Def_syracuseSevenMod32New30Step14Wave25Chunk118Classes
import Definitions.hex_29.hex_60.Def_syracuseSevenMod32New30Step14Wave25Chunk119Classes
import Definitions.hex_ce.hex_18.Def_syracuseSevenMod32New30Step14Wave25Chunk120Classes
import Definitions.hex_79.hex_81.Def_syracuseSevenMod32New30Step14Wave26Chunk121Classes
import Definitions.hex_ca.hex_e4.Def_syracuseSevenMod32New30Step14Wave26Chunk122Classes
import Definitions.hex_b0.hex_a5.Def_syracuseSevenMod32New30Step14Wave26Chunk123Classes
import Definitions.hex_35.hex_5c.Def_syracuseSevenMod32New30Step14Wave26Chunk124Classes
import Definitions.hex_1e.hex_e5.Def_syracuseSevenMod32New30Step14Wave26Chunk125Classes
import Definitions.hex_6f.hex_5b.Def_syracuseSevenMod32New30Step14Wave26Chunk126Classes
import Definitions.hex_c5.hex_78.Def_syracuseSevenMod32New30Step14Wave26Chunk127Classes
import Definitions.hex_f6.hex_9f.Def_syracuseSevenMod32New30Step14Wave26Chunk128Classes
import Definitions.hex_8f.hex_e1.Def_syracuseSevenMod32New30Step14Wave26Chunk129Classes
import Definitions.hex_e0.hex_e8.Def_syracuseSevenMod32New30Step14Wave26Chunk130Classes
import Definitions.hex_95.hex_4c.Def_syracuseSevenMod32New30Step14Wave26Chunk131Classes
import Definitions.hex_b8.hex_f0.Def_syracuseSevenMod32New30Step14Wave26Chunk132Classes
import Definitions.hex_c5.hex_4e.Def_syracuseSevenMod32New30Step14Wave26Chunk133Classes
import Definitions.hex_8a.hex_fa.Def_syracuseSevenMod32New30Step14Wave26Chunk134Classes
import Definitions.hex_0d.hex_d3.Def_syracuseSevenMod32New30Step14Wave26Chunk135Classes
import Definitions.hex_0f.hex_03.Def_syracuseSevenMod32New30Step14Wave26Chunk136Classes
import Definitions.hex_87.hex_50.Def_syracuseSevenMod32New30Step14Wave26Chunk137Classes
import Definitions.hex_89.hex_3d.Def_syracuseSevenMod32New30Step14Wave26Chunk138Classes
import Definitions.hex_c9.hex_e6.Def_syracuseSevenMod32New30Step14Wave26Chunk139Classes
import Definitions.hex_f8.hex_18.Def_syracuseSevenMod32New30Step14Wave26Chunk140Classes
import Definitions.hex_53.hex_07.Def_syracuseSevenMod32New30Step14Wave27Chunk141Classes
import Definitions.hex_0a.hex_04.Def_syracuseSevenMod32New30Step14Wave27Chunk142Classes
import Definitions.hex_be.hex_2a.Def_syracuseSevenMod32New30Step14Wave27Chunk143Classes
import Definitions.hex_f1.hex_ee.Def_syracuseSevenMod32New30Step14Wave27Chunk144Classes
import Definitions.hex_15.hex_9d.Def_syracuseSevenMod32New30Step14Wave27Chunk145Classes
import Definitions.hex_fb.hex_7d.Def_syracuseSevenMod32New30Step14Wave27Chunk146Classes
import Definitions.hex_c3.hex_a3.Def_syracuseSevenMod32New30Step14Wave27Chunk147Classes
import Definitions.hex_86.hex_7d.Def_syracuseSevenMod32New30Step14Wave27Chunk148Classes
import Definitions.hex_2f.hex_a2.Def_syracuseSevenMod32New30Step14Wave27Chunk149Classes
import Definitions.hex_4d.hex_ee.Def_syracuseSevenMod32New30Step14Wave27Chunk150Classes
import Definitions.hex_e1.hex_8d.Def_syracuseSevenMod32New30Step14Wave27Chunk151Classes
import Definitions.hex_ab.hex_0f.Def_syracuseSevenMod32New30Step14Wave27Chunk152Classes
import Definitions.hex_d8.hex_d0.Def_syracuseSevenMod32New30Step14Wave27Chunk153Classes
import Definitions.hex_b4.hex_05.Def_syracuseSevenMod32New30Step14Wave27Chunk154Classes
import Definitions.hex_a5.hex_58.Def_syracuseSevenMod32New30Step14Wave27Chunk155Classes
import Definitions.hex_a7.hex_36.Def_syracuseSevenMod32New30Step14Wave27Chunk156Classes
import Definitions.hex_9e.hex_e6.Def_syracuseSevenMod32New30Step14Wave27Chunk157Classes
import Definitions.hex_cd.hex_0b.Def_syracuseSevenMod32New30Step14Wave27Chunk158Classes
import Definitions.hex_a1.hex_ef.Def_syracuseSevenMod32New30Step14Wave27Chunk159Classes
import Definitions.hex_55.hex_ba.Def_syracuseSevenMod32New30Step14Wave27Chunk160Classes
import Definitions.hex_8c.hex_dc.Def_syracuseSevenMod32New30Step14Wave28Chunk161Classes
import Definitions.hex_85.hex_52.Def_syracuseSevenMod32New30Step14Wave28Chunk162Classes
import Definitions.hex_ef.hex_36.Def_syracuseSevenMod32New30Step14Wave28Chunk163Classes
import Definitions.hex_ad.hex_be.Def_syracuseSevenMod32New30Step14Wave28Chunk164Classes
import Definitions.hex_0e.hex_57.Def_syracuseSevenMod32New30Step14Wave28Chunk165Classes
import Definitions.hex_c6.hex_4a.Def_syracuseSevenMod32New30Step14Wave28Chunk166Classes
import Definitions.hex_0a.hex_6e.Def_syracuseSevenMod32New30Step14Wave28Chunk167Classes
import Definitions.hex_6e.hex_2b.Def_syracuseSevenMod32New30Step14Wave28Chunk168Classes
import Definitions.hex_5a.hex_5a.Def_syracuseSevenMod32New30Step14Wave28Chunk169Classes
import Definitions.hex_d5.hex_22.Def_syracuseSevenMod32New30Step14Wave28Chunk170Classes
import Definitions.hex_66.hex_90.Def_syracuseSevenMod32New30Step14Wave28Chunk171Classes
import Definitions.hex_49.hex_fc.Def_syracuseSevenMod32New30Step14Wave28Chunk172Classes
import Definitions.hex_fe.hex_21.Def_syracuseSevenMod32New30Step14Wave28Chunk173Classes
import Definitions.hex_21.hex_60.Def_syracuseSevenMod32New30Step14Wave28Chunk174Classes
import Definitions.hex_d9.hex_64.Def_syracuseSevenMod32New30Step14Wave28Chunk175Classes
import Definitions.hex_50.hex_b0.Def_syracuseSevenMod32New30Step14Wave28Chunk176Classes
import Definitions.hex_c9.hex_41.Def_syracuseSevenMod32New30Step14Wave28Chunk177Classes
import Definitions.hex_7a.hex_3d.Def_syracuseSevenMod32New30Step14Wave28Chunk178Classes
import Definitions.hex_3c.hex_1d.Def_syracuseSevenMod32New30Step14Wave28Chunk179Classes
import Definitions.hex_c3.hex_ef.Def_syracuseSevenMod32New30Step14Wave28Chunk180Classes
import Definitions.hex_24.hex_b7.Def_syracuseSevenMod32New30Step14Wave29Chunk181Classes
import Definitions.hex_3f.hex_bf.Def_syracuseSevenMod32New30Step14Wave29Chunk182Classes
import Definitions.hex_9f.hex_a9.Def_syracuseSevenMod32New30Step14Wave29Chunk183Classes
import Definitions.hex_c0.hex_b3.Def_syracuseSevenMod32New30Step14Wave29Chunk184Classes
import Definitions.hex_bd.hex_6e.Def_syracuseSevenMod32New30Step14Wave29Chunk185Classes
import Definitions.hex_cc.hex_63.Def_syracuseSevenMod32New30Step14Wave29Chunk186Classes
import Definitions.hex_98.hex_1d.Def_syracuseSevenMod32New30Step14Wave29Chunk187Classes
import Definitions.hex_8e.hex_25.Def_syracuseSevenMod32New30Step14Wave29Chunk188Classes
import Definitions.hex_d8.hex_6b.Def_syracuseSevenMod32New30Step14Wave29Chunk189Classes
import Definitions.hex_41.hex_c6.Def_syracuseSevenMod32New30Step14Wave29Chunk190Classes
import Definitions.hex_8a.hex_a2.Def_syracuseSevenMod32New30Step14Wave29Chunk191Classes
import Definitions.hex_62.hex_06.Def_syracuseSevenMod32New30Step14Wave29Chunk192Classes
import Definitions.hex_3a.hex_87.Def_syracuseSevenMod32New30Step14Wave29Chunk193Classes
import Definitions.hex_3b.hex_ce.Def_syracuseSevenMod32New30Step14Wave29Chunk194Classes
import Definitions.hex_c9.hex_8f.Def_syracuseSevenMod32New30Step14Wave29Chunk195Classes
import Definitions.hex_01.hex_b0.Def_syracuseSevenMod32New30Step14Wave29Chunk196Classes
import Definitions.hex_b5.hex_17.Def_syracuseSevenMod32New30Step14Wave29Chunk197Classes
import Definitions.hex_57.hex_ca.Def_syracuseSevenMod32New30Step14Wave29Chunk198Classes
import Definitions.hex_c7.hex_9d.Def_syracuseSevenMod32New30Step14Wave29Chunk199Classes
import Definitions.hex_cb.hex_10.Def_syracuseSevenMod32New30Step14Wave29Chunk200Classes
import Definitions.hex_f3.hex_0e.Def_syracuseSevenMod32New30Step14Wave30Chunk201Classes
import Definitions.hex_44.hex_9c.Def_syracuseSevenMod32New30Step14Wave30Chunk202Classes
import Definitions.hex_dd.hex_bb.Def_syracuseSevenMod32New30Step14Wave30Chunk203Classes
import Definitions.hex_bf.hex_b2.Def_syracuseSevenMod32New30Step14Wave30Chunk204Classes
import Definitions.hex_05.hex_10.Def_syracuseSevenMod32New30Step14Wave30Chunk205Classes
import Definitions.hex_15.hex_db.Def_syracuseSevenMod32New30Step14Wave30Chunk206Classes
import Definitions.hex_02.hex_c6.Def_syracuseSevenMod32New30Step14Wave30Chunk207Classes
import Definitions.hex_82.hex_45.Def_syracuseSevenMod32New30Step14Wave30Chunk208Classes
import Definitions.hex_71.hex_9b.Def_syracuseSevenMod32New30Step14Wave30Chunk209Classes
import Definitions.hex_18.hex_f3.Def_syracuseSevenMod32New30Step14Wave30Chunk210Classes
import Definitions.hex_26.hex_4a.Def_syracuseSevenMod32New30Step14Wave30Chunk211Classes
import Definitions.hex_bf.hex_db.Def_syracuseSevenMod32New30Step14Wave30Chunk212Classes
import Definitions.hex_65.hex_99.Def_syracuseSevenMod32New30Step14Wave30Chunk213Classes
import Definitions.hex_17.hex_50.Def_syracuseSevenMod32New30Step14Wave30Chunk214Classes
import Definitions.hex_3d.hex_6e.Def_syracuseSevenMod32New30Step14Wave30Chunk215Classes
import Definitions.hex_db.hex_15.Def_syracuseSevenMod32New30Step14Wave30Chunk216Classes
import Definitions.hex_74.hex_30.Def_syracuseSevenMod32New30Step14Wave30Chunk217Classes
import Definitions.hex_32.hex_6f.Def_syracuseSevenMod32New30Step14Wave30Chunk218Classes
import Definitions.hex_8d.hex_a0.Def_syracuseSevenMod32New30Step14Wave30Chunk219Classes
import Definitions.hex_41.hex_cd.Def_syracuseSevenMod32New30Step14Wave30Chunk220Classes
import Definitions.hex_d0.hex_f4.Def_syracuseSevenMod32New30Step14Wave31Chunk221Classes
import Definitions.hex_13.hex_4f.Def_syracuseSevenMod32New30Step14Wave31Chunk222Classes
import Definitions.hex_04.hex_89.Def_syracuseSevenMod32New30Step14Wave31Chunk223Classes
import Definitions.hex_93.hex_f2.Def_syracuseSevenMod32New30Step14Wave31Chunk224Classes
import Definitions.hex_dc.hex_96.Def_syracuseSevenMod32New30Step14Wave31Chunk225Classes
import Definitions.hex_e0.hex_12.Def_syracuseSevenMod32New30Step14Wave31Chunk226Classes
import Definitions.hex_76.hex_b8.Def_syracuseSevenMod32New30Step14Wave31Chunk227Classes
import Definitions.hex_06.hex_aa.Def_syracuseSevenMod32New30Step14Wave31Chunk228Classes
import Definitions.hex_9d.hex_92.Def_syracuseSevenMod32New30Step14Wave31Chunk229Classes
import Definitions.hex_e6.hex_41.Def_syracuseSevenMod32New30Step14Wave31Chunk230Classes
import Definitions.hex_74.hex_96.Def_syracuseSevenMod32New30Step14Wave31Chunk231Classes
import Definitions.hex_a9.hex_31.Def_syracuseSevenMod32New30Step14Wave31Chunk232Classes
import Definitions.hex_62.hex_34.Def_syracuseSevenMod32New30Step14Wave31Chunk233Classes
import Definitions.hex_b8.hex_83.Def_syracuseSevenMod32New30Step14Wave31Chunk234Classes
import Definitions.hex_69.hex_de.Def_syracuseSevenMod32New30Step14Wave31Chunk235Classes
import Definitions.hex_3c.hex_da.Def_syracuseSevenMod32New30Step14Wave31Chunk236Classes
import Definitions.hex_51.hex_f1.Def_syracuseSevenMod32New30Step14Wave31Chunk237Classes
import Definitions.hex_ed.hex_ad.Def_syracuseSevenMod32New30Step14Wave31Chunk238Classes
import Definitions.hex_e8.hex_ef.Def_syracuseSevenMod32New30Step14Wave31Chunk239Classes
import Definitions.hex_1c.hex_72.Def_syracuseSevenMod32New30Step14Wave31Chunk240Classes
import Definitions.hex_f4.hex_4c.Def_syracuseSevenMod32New30Step14Wave32Chunk241Classes
import Definitions.hex_3a.hex_2f.Def_syracuseSevenMod32New30Step14Wave32Chunk242Classes
import Definitions.hex_98.hex_79.Def_syracuseSevenMod32New30Step14Wave32Chunk243Classes
import Definitions.hex_4a.hex_9c.Def_syracuseSevenMod32New30Step14Wave32Chunk244Classes
import Definitions.hex_ce.hex_f8.Def_syracuseSevenMod32New30Step14Wave32Chunk245Classes
import Definitions.hex_bd.hex_3f.Def_syracuseSevenMod32New30Step14Wave32Chunk246Classes
import Definitions.hex_3e.hex_72.Def_syracuseSevenMod32New30Step14Wave32Chunk247Classes
import Definitions.hex_f0.hex_b7.Def_syracuseSevenMod32New30Step14Wave32Chunk248Classes
import Definitions.hex_9f.hex_14.Def_syracuseSevenMod32New30Step14Wave32Chunk249Classes
import Definitions.hex_e5.hex_9a.Def_syracuseSevenMod32New30Step14Wave32Chunk250Classes
import Definitions.hex_93.hex_e2.Def_syracuseSevenMod32New30Step14Wave32Chunk251Classes
import Definitions.hex_f6.hex_c3.Def_syracuseSevenMod32New30Step14Wave32Chunk252Classes
import Definitions.hex_e9.hex_6b.Def_syracuseSevenMod32New30Step14Wave32Chunk253Classes
import Definitions.hex_0d.hex_06.Def_syracuseSevenMod32New30Step14Wave32Chunk254Classes
import Definitions.hex_46.hex_af.Def_syracuseSevenMod32New30Step14Wave32Chunk255Classes
import Definitions.hex_ee.hex_a0.Def_syracuseSevenMod32New30Step14Wave32Chunk256Classes
import Definitions.hex_12.hex_3f.Def_syracuseSevenMod32New30Step14Wave32Chunk257Classes
import Definitions.hex_71.hex_b0.Def_syracuseSevenMod32New30Step14Wave32Chunk258Classes
import Definitions.hex_dc.hex_61.Def_syracuseSevenMod32New30Step14Wave32Chunk259Classes
import Definitions.hex_1d.hex_f1.Def_syracuseSevenMod32New30Step14Wave32Chunk260Classes
import Definitions.hex_d3.hex_2f.Def_syracuseSevenMod32New30Step14Wave33Chunk261Classes
import Definitions.hex_2a.hex_ff.Def_syracuseSevenMod32New30Step14Wave33Chunk262Classes
import Definitions.hex_4d.hex_0e.Def_syracuseSevenMod32New30Step14Wave33Chunk263Classes
import Definitions.hex_4f.hex_b4.Def_syracuseSevenMod32New30Step14Wave33Chunk264Classes
import Definitions.hex_41.hex_59.Def_syracuseSevenMod32New30Step14Wave33Chunk265Classes
import Definitions.hex_2d.hex_65.Def_syracuseSevenMod32New30Step14Wave33Chunk266Classes
import Definitions.hex_36.hex_16.Def_syracuseSevenMod32New30Step14Wave33Chunk267Classes
import Definitions.hex_00.hex_a1.Def_syracuseSevenMod32New30Step14Wave33Chunk268Classes
import Definitions.hex_69.hex_48.Def_syracuseSevenMod32New30Step14Wave33Chunk269Classes
import Definitions.hex_d2.hex_8c.Def_syracuseSevenMod32New30Step14Wave33Chunk270Classes
import Definitions.hex_3d.hex_0d.Def_syracuseSevenMod32New30Step14Wave33Chunk271Classes
import Definitions.hex_2d.hex_f7.Def_syracuseSevenMod32New30Step14Wave33Chunk272Classes
import Definitions.hex_1c.hex_61.Def_syracuseSevenMod32New30Step14Wave33Chunk273Classes
import Definitions.hex_a3.hex_d3.Def_syracuseSevenMod32New30Step14Wave33Chunk274Classes
import Definitions.hex_da.hex_16.Def_syracuseSevenMod32New30Step14Wave33Chunk275Classes
import Definitions.hex_61.hex_ad.Def_syracuseSevenMod32New30Step14Wave33Chunk276Classes
import Definitions.hex_6e.hex_ed.Def_syracuseSevenMod32New30Step14Wave33Chunk277Classes
import Definitions.hex_10.hex_de.Def_syracuseSevenMod32New30Step14Wave33Chunk278Classes
import Definitions.hex_60.hex_6c.Def_syracuseSevenMod32New30Step14Wave33Chunk279Classes
import Definitions.hex_79.hex_64.Def_syracuseSevenMod32New30Step14Wave33Chunk280Classes
import Definitions.hex_f9.hex_e9.Def_syracuseSevenMod32New30Step14Wave34Chunk281Classes
import Definitions.hex_92.hex_6b.Def_syracuseSevenMod32New30Step14Wave34Chunk282Classes
import Definitions.hex_99.hex_51.Def_syracuseSevenMod32New30Step14Wave34Chunk283Classes
import Definitions.hex_0e.hex_94.Def_syracuseSevenMod32New30Step14Wave34Chunk284Classes
import Definitions.hex_40.hex_22.Def_syracuseSevenMod32New30Step14Wave34Chunk285Classes
import Definitions.hex_12.hex_1a.Def_syracuseSevenMod32New30Step14Wave34Chunk286Classes
import Definitions.hex_0e.hex_01.Def_syracuseSevenMod32New30Step14Wave34Chunk287Classes
import Definitions.hex_f1.hex_7e.Def_syracuseSevenMod32New30Step14Wave34Chunk288Classes
import Definitions.hex_4d.hex_0e.Def_syracuseSevenMod32New30Step14Wave34Chunk289Classes
import Definitions.hex_1c.hex_a7.Def_syracuseSevenMod32New30Step14Wave34Chunk290Classes
import Definitions.hex_f7.hex_a7.Def_syracuseSevenMod32New30Step14Wave34Chunk291Classes
import Definitions.hex_72.hex_78.Def_syracuseSevenMod32New30Step14Wave34Chunk292Classes
import Definitions.hex_f8.hex_9f.Def_syracuseSevenMod32New30Step14Wave34Chunk293Classes
import Definitions.hex_8b.hex_3a.Def_syracuseSevenMod32New30Step14Wave34Chunk294Classes
import Definitions.hex_1a.hex_ee.Def_syracuseSevenMod32New30Step14Wave34Chunk295Classes
import Definitions.hex_ff.hex_4f.Def_syracuseSevenMod32New30Step14Wave34Chunk296Classes
import Definitions.hex_f0.hex_b8.Def_syracuseSevenMod32New30Step14Wave34Chunk297Classes
import Definitions.hex_11.hex_9c.Def_syracuseSevenMod32New30Step14Wave34Chunk298Classes
import Definitions.hex_b2.hex_8f.Def_syracuseSevenMod32New30Step14Wave34Chunk299Classes
import Definitions.hex_f8.hex_6f.Def_syracuseSevenMod32New30Step14Wave34Chunk300Classes
import Definitions.hex_e7.hex_10.Def_syracuseSevenMod32New30Step14Wave35Chunk301Classes
import Definitions.hex_bf.hex_af.Def_syracuseSevenMod32New30Step14Wave35Chunk302Classes
import Definitions.hex_18.hex_f9.Def_syracuseSevenMod32New30Step14Wave35Chunk303Classes
import Definitions.hex_9b.hex_82.Def_syracuseSevenMod32New30Step14Wave35Chunk304Classes
import Definitions.hex_aa.hex_ce.Def_syracuseSevenMod32New30Step14Wave35Chunk305Classes
import Definitions.hex_ed.hex_07.Def_syracuseSevenMod32New30Step14Wave35Chunk306Classes
import Definitions.hex_f6.hex_ab.Def_syracuseSevenMod32New30Step14Wave35Chunk307Classes
import Definitions.hex_b4.hex_c5.Def_syracuseSevenMod32New30Step14Wave35Chunk308Classes
import Definitions.hex_60.hex_7c.Def_syracuseSevenMod32New30Step14Wave35Chunk309Classes
import Definitions.hex_d4.hex_89.Def_syracuseSevenMod32New30Step14Wave35Chunk310Classes
import Definitions.hex_48.hex_38.Def_syracuseSevenMod32New30Step14Wave35Chunk311Classes
import Definitions.hex_a5.hex_cb.Def_syracuseSevenMod32New30Step14Wave35Chunk312Classes
import Definitions.hex_89.hex_4b.Def_syracuseSevenMod32New30Step14Wave35Chunk313Classes
import Definitions.hex_12.hex_11.Def_syracuseSevenMod32New30Step14Wave35Chunk314Classes
import Definitions.hex_71.hex_68.Def_syracuseSevenMod32New30Step14Wave35Chunk315Classes
import Definitions.hex_17.hex_62.Def_syracuseSevenMod32New30Step14Wave35Chunk316Classes
import Definitions.hex_6a.hex_53.Def_syracuseSevenMod32New30Step14Wave35Chunk317Classes
import Definitions.hex_08.hex_7d.Def_syracuseSevenMod32New30Step14Wave35Chunk318Classes
import Definitions.hex_22.hex_70.Def_syracuseSevenMod32New30Step14Wave35Chunk319Classes
import Definitions.hex_dd.hex_63.Def_syracuseSevenMod32New30Step14Wave35Chunk320Classes
import Definitions.hex_28.hex_f2.Def_syracuseSevenMod32New30Step14Wave35Chunk321Classes
import Theorems.hex_19.hex_a4.Thm_syracuse_descent_residual_seven_mod32_mod1073741824_certificate_remainder_112287
import Theorems.hex_2d.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk301
import Theorems.hex_0d.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk302
import Theorems.hex_67.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk303
import Theorems.hex_bd.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk304
import Theorems.hex_87.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk305
import Theorems.hex_4a.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk306
import Theorems.hex_a3.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk307
import Theorems.hex_ec.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk308
import Theorems.hex_85.hex_34.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk309
import Theorems.hex_a1.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk310
import Theorems.hex_ab.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk311
import Theorems.hex_33.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk312
import Theorems.hex_3b.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk313
import Theorems.hex_b8.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk314
import Theorems.hex_e3.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk315
import Theorems.hex_5a.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk316
import Theorems.hex_84.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk317
import Theorems.hex_73.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk318
import Theorems.hex_f2.hex_af.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk319
import Theorems.hex_7b.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk320
import Theorems.hex_28.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk321
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0


theorem solution (n : ℕ)
    (h : n % 128 = 39 ∨ n % 128 = 71 ∨ n % 128 = 103)
    (h256 : n % 256 ≠ 39 ∧ n % 256 ≠ 199)
    (h1024 : n % 1024 ≠ 423 ∧ n % 1024 ≠ 583 ∧ n % 1024 ≠ 999)
    (h4096 : n % 4096 ≠ 231 ∧ n % 4096 ≠ 615 ∧ n % 4096 ≠ 935 ∧ n % 4096 ≠ 1703 ∧ n % 4096 ≠ 3143 ∧ n % 4096 ≠ 3559 ∧ n % 4096 ≠ 3911)
    (h8192 : n % 8192 ∉ ({679, 1191, 2663, 3687, 4199, 4455, 5191, 5607, 5959, 6215,
      6375, 6631, 6983, 7079, 7399, 7495, 7847, 7911, 8103} : Finset ℕ))
    (h32768 : n % 32768 ∉ ({839, 1095, 2119, 2279, 2727, 2983, 3303, 4007, 6503, 6759,
      7783, 9959, 10055, 11079, 11943, 12967, 14439, 16743, 16871, 17735,
      17767, 19623, 20199, 21223, 23399, 24647, 24679, 25703, 25831, 26087,
      26535, 27111, 27975, 28999, 29863, 30311, 30887} : Finset ℕ))
    (h65536 : n % 65536 ∉ ({359, 1351, 2407, 2791, 2887, 3239, 3815, 4775, 5863, 6247,
      7015, 8263, 8551, 9319, 9543, 10151, 10727, 11431, 12007, 12615,
      12775, 13671, 13927, 14503, 15207, 16455, 17127, 17223, 17479, 17511,
      18343, 18919, 19111, 19367, 19687, 20807, 21735, 22119, 22695, 22887,
      23143, 25415, 25671, 26343, 26439, 27303, 27559, 27879, 28327, 31079,
      31335, 33255, 34151, 34535, 34631, 36519, 37607, 37735, 40039, 41063,
      41447, 42215, 42343, 42471, 43111, 43335, 44359, 45223, 45799, 46247,
      46407, 48295, 49255, 50407, 50663, 51271, 51431, 52071, 52551, 53159,
      53319, 54375, 54439, 55207, 56935, 57671, 58983, 59463, 59559, 59623,
      60231, 61351, 62119, 62279, 63335, 63591, 64167, 64871, 65127} : Finset ℕ))
    (h524288 : n % 524288 ∉ ({
          6055, 12199, 13031, 17639, 20391, 20551, 24423, 25447, 26695, 26855, 27495, 30055, 30567,
          31591, 32103, 35175, 39783, 41319, 55463, 59719, 60071, 62791, 68935, 69287, 74215,
          77127, 80999, 83431, 84071, 87143, 88167, 91751, 96359, 97895, 109287, 112359, 115431,
          116455, 116647, 120039, 124647, 125863, 126183, 133991, 136039, 140647, 151719, 154791,
          157863, 158887, 162119, 162471, 164167, 167079, 168263, 168615, 168775, 172871, 173383,
          176455, 176615, 181063, 182087, 182759, 187495, 190279, 190567, 196711, 204903, 215783,
          218855, 219047, 224999, 225191, 225351, 229447, 233191, 235367, 236903, 237639, 238663,
          239975, 243047, 244071, 244583, 246855, 252263, 258215, 261287, 267431, 270663, 272711,
          275271, 275623, 275783, 281415, 281927, 289607, 289895, 291943, 296039, 296551, 300647,
          301159, 304231, 308839, 309863, 318055, 318183, 320231, 324327, 324839, 328935, 329447,
          331847, 332519, 337127, 337991, 338151, 340839, 341863, 343399, 346183, 346343, 346471,
          346983, 352615, 360615, 360807, 362663, 366759, 367271, 371367, 371879, 374951, 379559,
          380583, 381255, 381415, 385511, 385863, 388775, 393703, 394727, 395079, 398439, 400487,
          402919, 403047, 403559, 409191, 409703, 417383, 423847, 426727, 427943, 428775, 431335,
          431847, 436135, 437159, 437479, 437991, 442439, 444263, 445351, 445671, 445799, 447335,
          447847, 451655, 451943, 457063, 460135, 469159, 471207, 473767, 474279, 477511, 479911,
          480423, 480583, 483655, 484679, 487911, 488103, 488263, 492871, 494055, 494407, 502247,
          509031, 513639, 522855
        } : Finset ℕ))
    (h1048576 : n % 1048576 ∉ ({
          5287, 8519, 10567, 13479, 13639, 19783, 27751, 29799, 33895, 39015, 42087, 56039, 58087,
          62183, 67303, 70375, 81255, 84327, 90471, 98663, 105127, 109223, 117415, 118439, 123719,
          126631, 132935, 140903, 147047, 155239, 161703, 165799, 169191, 173991, 175015, 175335,
          180295, 182119, 183207, 183527, 185191, 189511, 207015, 209063, 212135, 215367, 218279,
          218439, 221511, 222535, 225767, 230727, 231911, 240103, 246887, 275175, 292199, 294247,
          297319, 303463, 322215, 331431, 353895, 360039, 378791, 382183, 388007, 388327, 396135,
          398183, 413863, 416935, 420007, 421031, 424263, 426311, 429223, 430407, 435527, 438599,
          438759, 444903, 449639, 452711, 458855, 467047, 477927, 480999, 487143, 495335, 499047,
          502119, 505191, 506215, 514407, 537415, 543559, 551751, 558695, 562791, 570983, 572007,
          580199, 586983, 591079, 593991, 599271, 600135, 600295, 602983, 604007, 608327, 608487,
          609127, 622759, 624807, 628903, 634023, 637095, 643399, 643559, 647655, 655847, 656871,
          660583, 662631, 665063, 665703, 671847, 688871, 690919, 693991, 700135, 707943, 709991,
          714087, 719207, 722279, 735911, 742055, 750247, 750407, 756551, 775783, 784999, 792487,
          798631, 804071, 806823, 806983, 810855, 811879, 813127, 813287, 813927, 816999, 818023,
          826215, 841895, 846151, 849223, 855367, 860647, 863559, 867431, 869863, 870503, 873575,
          874599, 882791, 895719, 898791, 901863, 902887, 911079, 927079, 948903, 955047, 955207,
          959303, 967495, 968519, 976711, 1005479, 1011623, 1011783, 1015879, 1021799, 1024071,
          1025095, 1031015, 1033287, 1044647, 1047719
        } : Finset ℕ))
    (h21_11 : n % 2097152 ∉ syracuseSevenMod32New21Step11Classes)
    (h21_12 : n % 2097152 ∉ syracuseSevenMod32New21Step12Classes)
    (h22_11 : n % 4194304 ∉ syracuseSevenMod32New22Step11Classes)
    (h22_12 : n % 4194304 ∉ syracuseSevenMod32New22Step12Classes)
    (h22_13 : n % 4194304 ∉ syracuseSevenMod32New22Step13Classes)
    (h23_11_01 : n % 8388608 ∉ syracuseSevenMod32New23Step11Chunk01Classes)
    (h23_12_01 : n % 8388608 ∉ syracuseSevenMod32New23Step12Chunk01Classes)
    (h23_13_01 : n % 8388608 ∉ syracuseSevenMod32New23Step13Chunk01Classes)
    (h23_13_02 : n % 8388608 ∉ syracuseSevenMod32New23Step13Chunk02Classes)
    (h24_11_01 : n % 16777216 ∉ syracuseSevenMod32New24Step11Chunk01Classes)
    (h24_12_01 : n % 16777216 ∉ syracuseSevenMod32New24Step12Chunk01Classes)
    (h24_13_01 : n % 16777216 ∉ syracuseSevenMod32New24Step13Chunk01Classes)
    (h24_13_02 : n % 16777216 ∉ syracuseSevenMod32New24Step13Chunk02Classes)
    (h24_14_01 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk01Classes)
    (h24_14_02 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk02Classes)
    (h24_14_03 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk03Classes)
    (h24_14_04 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk04Classes)
    (h24_14_05 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk05Classes)
    (h25_11_01 : n % 33554432 ∉ syracuseSevenMod32New25Step11Chunk01Classes)
    (h25_12_01 : n % 33554432 ∉ syracuseSevenMod32New25Step12Chunk01Classes)
    (h25_13_01 : n % 33554432 ∉ syracuseSevenMod32New25Step13Chunk01Classes)
    (h25_13_02 : n % 33554432 ∉ syracuseSevenMod32New25Step13Chunk02Classes)
    (h25_14_01 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk01Classes)
    (h25_14_02 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk02Classes)
    (h25_14_03 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk03Classes)
    (h25_14_04 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk04Classes)
    (h25_14_05 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk05Classes)
    (h25_15_01 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk01Classes)
    (h25_15_02 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk02Classes)
    (h25_15_03 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk03Classes)
    (h25_15_04 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk04Classes)
    (h25_15_05 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk05Classes)
    (h25_15_06 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk06Classes)
    (h25_15_07 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk07Classes)
    (h25_15_08 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk08Classes)
    (h25_15_09 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk09Classes)
    (h25_15_10 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk10Classes)
    (h25_15_11 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk11Classes)
    (h25_15_12 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk12Classes)
    (h25_15_13 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk13Classes)
    (hlarge : 2310000 ≤ n)
    (hnew : n % 67108864 ∉ ([1895, 2535, 4967, 9031, 12455, 15079, 16711, 18535, 22375, 35143, 36583, 45895, 46311, 49319, 55015, 59239, 60327, 61511, 76103, 89447, 95559, 111975, 113767, 129767] : List ℕ))
    (hadditional : n % 67108864 ∉ ([130215, 133223, 137063, 137895, 140359, 144199, 156135, 176999, 186983, 195431, 200359, 206183, 207591, 210855, 213095, 213863, 216743, 225447, 230503, 233319, 233959, 243303, 248135, 254439] : List ℕ))
    (hmore : n % 67108864 ∉ ([256679, 257703, 267591, 270439, 273063, 273255, 280167, 280807, 284007, 288071, 296167, 302247, 306279, 312167, 313191, 313831, 314023, 316231, 329575, 332647, 337511, 339303, 342759, 345831, 348071, 350055, 359591, 363623, 363687, 365671, 370759, 371175, 376423, 380263, 383303, 383335, 387175, 400103, 404807, 414535, 423239, 425831, 427495, 437415, 439655, 440039, 443495, 444327] : List ℕ))
    (hnext : n % 67108864 ∉ ([456039, 459495, 460903, 465575, 468455, 470247, 496807, 497991, 501671, 514663, 524359, 538535, 539751, 542567, 557799, 560999, 575815, 576615, 581479, 599911, 602183, 610471, 616551, 620391, 622663, 623847, 641511, 649031, 651431, 664391, 664807, 673895, 674919, 679783, 682055, 687271, 688295, 697191, 710823, 710983, 714055, 717287, 722151, 725159, 739399, 745639, 746855, 751527] : List ℕ))
    (hw1 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk01Classes)
    (hw2 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk02Classes)
    (hw3 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk03Classes)
    (hw4 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk04Classes)
    (hw5 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk05Classes)
    (hw6 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk06Classes)
    (hw7 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk07Classes)
    (hw8 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk08Classes)
    (hw9 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk09Classes)
    (hw10 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk10Classes)
    (hw11 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk11Classes)
    (hw12 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk12Classes)
    (hw13 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk13Classes)
    (hw14 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk14Classes)
    (hw15 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk15Classes)
    (hw16 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk16Classes)
    (hw17 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk17Classes)
    (hw18 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk18Classes)
    (hw19 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk19Classes)
    (hw20 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave20Chunk20Classes)
    (hw21 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk21Classes)
    (hw22 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk22Classes)
    (hw23 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk23Classes)
    (hw24 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk24Classes)
    (hw25 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk25Classes)
    (hw26 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk26Classes)
    (hw27 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk27Classes)
    (hw28 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk28Classes)
    (hw29 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk29Classes)
    (hw30 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk30Classes)
    (hw31 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk31Classes)
    (hw32 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk32Classes)
    (hw33 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk33Classes)
    (hw34 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk34Classes)
    (hw35 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk35Classes)
    (hw36 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk36Classes)
    (hw37 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk37Classes)
    (hw38 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk38Classes)
    (hw39 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk39Classes)
    (hw40 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave21Chunk40Classes)
    (hw41 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk41Classes)
    (hw42 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk42Classes)
    (hw43 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk43Classes)
    (hw44 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk44Classes)
    (hw45 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk45Classes)
    (hw46 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk46Classes)
    (hw47 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk47Classes)
    (hw48 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk48Classes)
    (hw49 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk49Classes)
    (hw50 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk50Classes)
    (hw51 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk51Classes)
    (hw52 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk52Classes)
    (hw53 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk53Classes)
    (hw54 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk54Classes)
    (hw55 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk55Classes)
    (hw56 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk56Classes)
    (hw57 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk57Classes)
    (hw58 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk58Classes)
    (hw59 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk59Classes)
    (hw60 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave22Chunk60Classes)
    (hw61 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk61Classes)
    (hw62 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk62Classes)
    (hw63 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk63Classes)
    (hw64 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk64Classes)
    (hw65 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk65Classes)
    (hw66 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk66Classes)
    (hw67 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk67Classes)
    (hw68 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk68Classes)
    (hw69 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk69Classes)
    (hw70 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk70Classes)
    (hw71 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk71Classes)
    (hw72 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk72Classes)
    (hw73 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk73Classes)
    (hw74 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk74Classes)
    (hw75 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk75Classes)
    (hw76 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk76Classes)
    (hw77 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk77Classes)
    (hw78 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk78Classes)
    (hw79 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk79Classes)
    (hw80 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave23Chunk80Classes)
    (hw81 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk81Classes)
    (hw82 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk82Classes)
    (hw83 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk83Classes)
    (hw84 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk84Classes)
    (hw85 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk85Classes)
    (hw86 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk86Classes)
    (hw87 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk87Classes)
    (hw88 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk88Classes)
    (hw89 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk89Classes)
    (hw90 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk90Classes)
    (hw91 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk91Classes)
    (hw92 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk92Classes)
    (hw93 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk93Classes)
    (hw94 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk94Classes)
    (hw95 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk95Classes)
    (hw96 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk96Classes)
    (hw97 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk97Classes)
    (hw98 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk98Classes)
    (hw99 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk99Classes)
    (hw100 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave24Chunk100Classes)
    (hw101 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk101Classes)
    (hw102 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk102Classes)
    (hw103 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk103Classes)
    (hw104 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk104Classes)
    (hw105 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk105Classes)
    (hw106 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk106Classes)
    (hw107 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk107Classes)
    (hw108 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk108Classes)
    (hw109 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk109Classes)
    (hw110 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk110Classes)
    (hw111 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk111Classes)
    (hw112 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk112Classes)
    (hw113 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk113Classes)
    (hw114 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk114Classes)
    (hw115 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk115Classes)
    (hw116 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk116Classes)
    (hw117 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk117Classes)
    (hw118 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk118Classes)
    (hw119 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk119Classes)
    (hw120 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave25Chunk120Classes)
    (hw121 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk121Classes)
    (hw122 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk122Classes)
    (hw123 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk123Classes)
    (hw124 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk124Classes)
    (hw125 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk125Classes)
    (hw126 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk126Classes)
    (hw127 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk127Classes)
    (hw128 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk128Classes)
    (hw129 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk129Classes)
    (hw130 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk130Classes)
    (hw131 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk131Classes)
    (hw132 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk132Classes)
    (hw133 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk133Classes)
    (hw134 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk134Classes)
    (hw135 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk135Classes)
    (hw136 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk136Classes)
    (hw137 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk137Classes)
    (hw138 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk138Classes)
    (hw139 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk139Classes)
    (hw140 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave26Chunk140Classes)
    (hw141 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk141Classes)
    (hw142 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk142Classes)
    (hw143 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk143Classes)
    (hw144 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk144Classes)
    (hw145 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk145Classes)
    (hw146 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk146Classes)
    (hw147 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk147Classes)
    (hw148 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk148Classes)
    (hw149 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk149Classes)
    (hw150 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk150Classes)
    (hw151 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk151Classes)
    (hw152 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk152Classes)
    (hw153 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk153Classes)
    (hw154 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk154Classes)
    (hw155 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk155Classes)
    (hw156 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk156Classes)
    (hw157 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk157Classes)
    (hw158 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk158Classes)
    (hw159 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk159Classes)
    (hw160 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave27Chunk160Classes)
    (hw161 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk161Classes)
    (hw162 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk162Classes)
    (hw163 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk163Classes)
    (hw164 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk164Classes)
    (hw165 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk165Classes)
    (hw166 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk166Classes)
    (hw167 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk167Classes)
    (hw168 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk168Classes)
    (hw169 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk169Classes)
    (hw170 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk170Classes)
    (hw171 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk171Classes)
    (hw172 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk172Classes)
    (hw173 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk173Classes)
    (hw174 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk174Classes)
    (hw175 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk175Classes)
    (hw176 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk176Classes)
    (hw177 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk177Classes)
    (hw178 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk178Classes)
    (hw179 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk179Classes)
    (hw180 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave28Chunk180Classes)
    (hw181 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk181Classes)
    (hw182 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk182Classes)
    (hw183 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk183Classes)
    (hw184 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk184Classes)
    (hw185 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk185Classes)
    (hw186 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk186Classes)
    (hw187 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk187Classes)
    (hw188 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk188Classes)
    (hw189 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk189Classes)
    (hw190 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk190Classes)
    (hw191 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk191Classes)
    (hw192 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk192Classes)
    (hw193 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk193Classes)
    (hw194 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk194Classes)
    (hw195 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk195Classes)
    (hw196 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk196Classes)
    (hw197 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk197Classes)
    (hw198 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk198Classes)
    (hw199 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk199Classes)
    (hw200 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave29Chunk200Classes)
    (hw201 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk201Classes)
    (hw202 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk202Classes)
    (hw203 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk203Classes)
    (hw204 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk204Classes)
    (hw205 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk205Classes)
    (hw206 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk206Classes)
    (hw207 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk207Classes)
    (hw208 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk208Classes)
    (hw209 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk209Classes)
    (hw210 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk210Classes)
    (hw211 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk211Classes)
    (hw212 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk212Classes)
    (hw213 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk213Classes)
    (hw214 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk214Classes)
    (hw215 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk215Classes)
    (hw216 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk216Classes)
    (hw217 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk217Classes)
    (hw218 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk218Classes)
    (hw219 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk219Classes)
    (hw220 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave30Chunk220Classes)
    (hw221 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk221Classes)
    (hw222 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk222Classes)
    (hw223 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk223Classes)
    (hw224 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk224Classes)
    (hw225 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk225Classes)
    (hw226 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk226Classes)
    (hw227 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk227Classes)
    (hw228 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk228Classes)
    (hw229 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk229Classes)
    (hw230 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk230Classes)
    (hw231 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk231Classes)
    (hw232 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk232Classes)
    (hw233 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk233Classes)
    (hw234 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk234Classes)
    (hw235 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk235Classes)
    (hw236 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk236Classes)
    (hw237 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk237Classes)
    (hw238 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk238Classes)
    (hw239 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk239Classes)
    (hw240 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave31Chunk240Classes)
    (hw241 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk241Classes)
    (hw242 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk242Classes)
    (hw243 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk243Classes)
    (hw244 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk244Classes)
    (hw245 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk245Classes)
    (hw246 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk246Classes)
    (hw247 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk247Classes)
    (hw248 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk248Classes)
    (hw249 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk249Classes)
    (hw250 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk250Classes)
    (hw251 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk251Classes)
    (hw252 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk252Classes)
    (hw253 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk253Classes)
    (hw254 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk254Classes)
    (hw255 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk255Classes)
    (hw256 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk256Classes)
    (hw257 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk257Classes)
    (hw258 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk258Classes)
    (hw259 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk259Classes)
    (hw260 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave32Chunk260Classes)
    (hw261 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk261Classes)
    (hw262 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk262Classes)
    (hw263 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk263Classes)
    (hw264 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk264Classes)
    (hw265 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk265Classes)
    (hw266 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk266Classes)
    (hw267 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk267Classes)
    (hw268 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk268Classes)
    (hw269 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk269Classes)
    (hw270 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk270Classes)
    (hw271 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk271Classes)
    (hw272 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk272Classes)
    (hw273 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk273Classes)
    (hw274 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk274Classes)
    (hw275 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk275Classes)
    (hw276 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk276Classes)
    (hw277 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk277Classes)
    (hw278 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk278Classes)
    (hw279 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk279Classes)
    (hw280 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave33Chunk280Classes)
    (hw281 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk281Classes)
    (hw282 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk282Classes)
    (hw283 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk283Classes)
    (hw284 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk284Classes)
    (hw285 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk285Classes)
    (hw286 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk286Classes)
    (hw287 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk287Classes)
    (hw288 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk288Classes)
    (hw289 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk289Classes)
    (hw290 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk290Classes)
    (hw291 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk291Classes)
    (hw292 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk292Classes)
    (hw293 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk293Classes)
    (hw294 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk294Classes)
    (hw295 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk295Classes)
    (hw296 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk296Classes)
    (hw297 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk297Classes)
    (hw298 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk298Classes)
    (hw299 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk299Classes)
    (hw300 : n % 1073741824 ∉ syracuseSevenMod32New30Step14Wave34Chunk300Classes) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hw301 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk301Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk301 n hw301⟩
  by_cases hw302 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk302Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk302 n hw302⟩
  by_cases hw303 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk303Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk303 n hw303⟩
  by_cases hw304 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk304Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk304 n hw304⟩
  by_cases hw305 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk305Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk305 n hw305⟩
  by_cases hw306 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk306Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk306 n hw306⟩
  by_cases hw307 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk307Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk307 n hw307⟩
  by_cases hw308 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk308Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk308 n hw308⟩
  by_cases hw309 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk309Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk309 n hw309⟩
  by_cases hw310 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk310Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk310 n hw310⟩
  by_cases hw311 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk311Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk311 n hw311⟩
  by_cases hw312 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk312Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk312 n hw312⟩
  by_cases hw313 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk313Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk313 n hw313⟩
  by_cases hw314 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk314Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk314 n hw314⟩
  by_cases hw315 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk315Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk315 n hw315⟩
  by_cases hw316 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk316Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk316 n hw316⟩
  by_cases hw317 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk317Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk317 n hw317⟩
  by_cases hw318 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk318Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk318 n hw318⟩
  by_cases hw319 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk319Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk319 n hw319⟩
  by_cases hw320 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk320Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk320 n hw320⟩
  by_cases hw321 : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk321Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave35_chunk321 n hw321⟩
  · exact syracuse_descent_residual_seven_mod32_mod1073741824_certificate_remainder_112287 n h h256 h1024 h4096 h8192 h32768 h65536 h524288 h1048576 h21_11 h21_12 h22_11 h22_12 h22_13 h23_11_01 h23_12_01 h23_13_01 h23_13_02 h24_11_01 h24_12_01 h24_13_01 h24_13_02 h24_14_01 h24_14_02 h24_14_03 h24_14_04 h24_14_05 h25_11_01 h25_12_01 h25_13_01 h25_13_02 h25_14_01 h25_14_02 h25_14_03 h25_14_04 h25_14_05 h25_15_01 h25_15_02 h25_15_03 h25_15_04 h25_15_05 h25_15_06 h25_15_07 h25_15_08 h25_15_09 h25_15_10 h25_15_11 h25_15_12 h25_15_13 hlarge hnew hadditional hmore hnext hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10 hw11 hw12 hw13 hw14 hw15 hw16 hw17 hw18 hw19 hw20 hw21 hw22 hw23 hw24 hw25 hw26 hw27 hw28 hw29 hw30 hw31 hw32 hw33 hw34 hw35 hw36 hw37 hw38 hw39 hw40 hw41 hw42 hw43 hw44 hw45 hw46 hw47 hw48 hw49 hw50 hw51 hw52 hw53 hw54 hw55 hw56 hw57 hw58 hw59 hw60 hw61 hw62 hw63 hw64 hw65 hw66 hw67 hw68 hw69 hw70 hw71 hw72 hw73 hw74 hw75 hw76 hw77 hw78 hw79 hw80 hw81 hw82 hw83 hw84 hw85 hw86 hw87 hw88 hw89 hw90 hw91 hw92 hw93 hw94 hw95 hw96 hw97 hw98 hw99 hw100 hw101 hw102 hw103 hw104 hw105 hw106 hw107 hw108 hw109 hw110 hw111 hw112 hw113 hw114 hw115 hw116 hw117 hw118 hw119 hw120 hw121 hw122 hw123 hw124 hw125 hw126 hw127 hw128 hw129 hw130 hw131 hw132 hw133 hw134 hw135 hw136 hw137 hw138 hw139 hw140 hw141 hw142 hw143 hw144 hw145 hw146 hw147 hw148 hw149 hw150 hw151 hw152 hw153 hw154 hw155 hw156 hw157 hw158 hw159 hw160 hw161 hw162 hw163 hw164 hw165 hw166 hw167 hw168 hw169 hw170 hw171 hw172 hw173 hw174 hw175 hw176 hw177 hw178 hw179 hw180 hw181 hw182 hw183 hw184 hw185 hw186 hw187 hw188 hw189 hw190 hw191 hw192 hw193 hw194 hw195 hw196 hw197 hw198 hw199 hw200 hw201 hw202 hw203 hw204 hw205 hw206 hw207 hw208 hw209 hw210 hw211 hw212 hw213 hw214 hw215 hw216 hw217 hw218 hw219 hw220 hw221 hw222 hw223 hw224 hw225 hw226 hw227 hw228 hw229 hw230 hw231 hw232 hw233 hw234 hw235 hw236 hw237 hw238 hw239 hw240 hw241 hw242 hw243 hw244 hw245 hw246 hw247 hw248 hw249 hw250 hw251 hw252 hw253 hw254 hw255 hw256 hw257 hw258 hw259 hw260 hw261 hw262 hw263 hw264 hw265 hw266 hw267 hw268 hw269 hw270 hw271 hw272 hw273 hw274 hw275 hw276 hw277 hw278 hw279 hw280 hw281 hw282 hw283 hw284 hw285 hw286 hw287 hw288 hw289 hw290 hw291 hw292 hw293 hw294 hw295 hw296 hw297 hw298 hw299 hw300 hw301 hw302 hw303 hw304 hw305 hw306 hw307 hw308 hw309 hw310 hw311 hw312 hw313 hw314 hw315 hw316 hw317 hw318 hw319 hw320 hw321
